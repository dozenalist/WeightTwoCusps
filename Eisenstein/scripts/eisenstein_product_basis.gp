\\ Exact product coordinates for PARI's full cusp basis. Load with
\\   read("Eisenstein/scripts/eisenstein_product_basis.gp");
\\   R = ep_basis(54, 4); ep_terms(R, 1)
\\ See Eisenstein/README.md for normalizations and the return format.

ep_characters(N) = {
  if(type(N) != "t_INT" || N < 1, error("level must be a positive integer"));
  select(a -> gcd(a, N) == 1, [1..N]);
}

\\ For each nebentypus collect the primitive character pairs and dilations.
\\ A character is [conductor, Conrey label], including [1,1] for the unit.
ep_catalog(N, G, labels, preferred_order) = {
  my(primitive = vector(N, i, List()), shapes = vector(N, i, [List(),List()]));
  my(parity = vector(N), primitive_log);
  for(i = 1, #labels,
    my(a = labels[i], chi = znconreylog(G, a));
    parity[a] = zncharisodd(G, chi);
    my(conductor = znconreyconductor(G, chi, &primitive_log));
    if(type(conductor) == "t_VEC", conductor = conductor[1]);
    my(b = if(conductor == 1, 1, conductor == N, a,
              znconreyexp(znstar(conductor, 1), primitive_log)));
    my(small = N == 1 || Mod(a,N)^preferred_order == 1);
    listput(primitive[conductor], [a, b, small]);
  );
  fordiv(N, f, fordiv(N/f, g,
    my(dilations = divisors(N/(f*g)));
    for(i = 1, #primitive[f], for(j = 1, #primitive[g],
      my(a = primitive[f][i], b = primitive[g][j]);
      my(u = if(N == 1, 1, (a[1]*b[1]) % N), tier = if(a[3] && b[3],1,2));
      for(h = 1, #dilations,
        listput(shapes[u][tier], [[f,a[2]], [g,b[2]], dilations[h]]));
    ));
  ));
  [parity, shapes];
}

ep_factors(shapes, weight) = {
  my(result = List());
  for(i = 1, #shapes,
    my(s = shapes[i]);
    if(weight == 1 && cmp(s[1], s[2]) > 0, next); \\ symmetric divisor sum
    if(weight == 2 && s == [[1,1],[1,1],1], next); \\ bare E2
    listput(result, concat([weight], s));
  );
  Vec(result);
}

ep_root(m) = if(m == 1, 1, m == 2, -1, Mod('t, polcyclo(m, 't)));

\\ All value tables use the same embedding zeta_m = exp(2*pi*i/m).
ep_character_values(ch, m, zeta, ~cache) = {
  my(key = ["char",ch], values);
  if(mapisdefined(cache, key, &values), return(values));
  my(f = ch[1], G = znstar(f, 1), logchi = znconreylog(G, ch[2]));
  values = vector(f, n,
    my(twist = chareval(G, logchi, n));
    if(twist < 0, 0, twist == 0, 1, twist == 1/2, -1, zeta^(m*twist))
  );
  mapput(cache, key, values);
  values;
}

\\ L(1-w,chi)/2 via the generalized Bernoulli number. The character is
\\ primitive, so the modulus used here is its conductor.
ep_constant(w, values) = {
  my(f = #values, bernoulli = bernpol(w, 'x));
  -f^(w-1) * sum(a = 1, f, values[a] * subst(bernoulli, 'x, a/f)) / (2*w);
}

\\ PARI convention: alpha is the character on the weighted divisor.
ep_base_coeffs(w, alpha, beta, last, m, zeta, ~cache) = {
  my(key = ["base",w,alpha,beta,last], v);
  if(mapisdefined(cache, key, &v), return(v));
  my(left = ep_character_values(alpha, m, zeta, ~cache));
  my(right = ep_character_values(beta, m, zeta, ~cache));
  v = vector(last+1);
  if(#right == 1, v[1] = ep_constant(w, left));
  if(w == 1 && #left == 1, v[1] += ep_constant(w, right));
  for(a = 1, last,
    my(weighted = left[1+(a-1)%#left] * a^(w-1));
    if(weighted,
      for(b = 1, last\a, v[1+a*b] += weighted * right[1+(b-1)%#right]));
  );
  mapput(cache, key, v);
  v;
}

ep_factor_poly(F, last, m, zeta, ~cache) = {
  my(key = ["factor",F,last], poly);
  if(mapisdefined(cache, key, &poly), return(poly));
  my([w,alpha,beta,d] = F, v = ep_base_coeffs(w, alpha, beta, last, m, zeta, ~cache));
  \\ Dilation uses q -> q^d, with no determinant normalization.
  poly = Polrev(vector(last\d+1, i, v[i]), 'x);
  if(d > 1, poly = subst(poly, 'x, 'x^d));
  if(w == 2 && alpha == [1,1] && beta == [1,1],
    poly = Polrev(v, 'x) - d*poly);
  mapput(cache, key, poly);
  poly;
}

\\ A term [1,F,H] denotes F*H. [p,F,H] denotes T_p(F*H), with p = 1 mod N.
ep_column(term, last, m, zeta, ~cache) = {
  my([p,F,H] = term, precision = p*last);
  my(left = ep_factor_poly(F, precision, m, zeta, ~cache));
  my(right = ep_factor_poly(H, precision, m, zeta, ~cache));
  my(v = Vecrev(left*right, precision+1));
  if(p == 1, return(Col(v[1..last+1])));
  my(scale = p^(F[1]+H[1]-1));
  vector(last+1, i, my(n=i-1); v[1+p*n] + if(n%p == 0, scale*v[1+n/p], 0))~;
}

ep_embed(M, from, m, zeta) = {
  if(!from || m%from, error("incompatible cyclotomic orders ", [from,m]));
  if(from == m && m > 2, return(M));
  subst(lift(M), 't, zeta^(m/from));
}

ep_target(space, last, m, zeta) = {
  ep_embed(mfcoefs(space,last), poliscyclo(mfparams(space)[5]), m, zeta);
}

\\ Keep a maximal independent set across batches. Solve on a nonsingular
\\ minor, then test every coefficient (including a_0) of every target.
ep_extend(state, fresh, target, last, m, zeta, ~cache) = {
  my(terms = concat(state[1], Vec(fresh)));
  my(newcols = vector(#fresh, i, ep_column(fresh[i], last, m, zeta, ~cache)));
  my(P = Mat(concat(Vec(state[2]), newcols)));
  if(type(zeta) == "t_INTMOD", P *= Mod(1,zeta.mod));
  my([rows,cols] = matindexrank(P));
  my(A = vecextract(P, "..", cols), coordinates = 0);
  if(#cols >= matsize(target)[2],
    my(X = matsolve(vecextract(A, rows, ".."), vecextract(target, rows, "..")));
    if(A*X == target, coordinates = X);
  );
  [vecextract(terms, cols), A, coordinates];
}

ep_result(N, k, a, last, m, dimension, state) = {
  Map(["level",N; "weight",k; "conrey",a; "sturm_bound",last;
       "field_order",m; "dimension",dimension; "products",state[1];
       "coordinates",state[3]]);
}

\\ Possible nonzero denominator classes for a raised character Eisenstein
\\ factor. Mirrors AllowsDenominator in Eisenstein/CuspProduct/Support.lean.
ep_disjoint_factors(F,H,ds) = {
  for(i=1,#ds,
    my(d=ds[i], v=gcd(d,F[4])*F[2][1], w=gcd(d,H[4])*H[2][1]);
    if(d%v==0 && gcd(d/v,F[3][1])==1 && d%w==0 && gcd(d/w,H[3][1])==1,
      return(0));
  );
  1;
}

ep_search_columns(N, k, conrey, labels, catalog, tiers, state, target, m, zeta, block, {disjoint=0}) = {
  my([parity,shapes] = catalog, cache = Map(), pending = List(), last = matsize(target)[1]-1);
  my(ds = if(disjoint,divisors(N),[]));
  for(h = 1, #labels,
    my(a = labels[h], b = if(N == 1, 1, lift(Mod(conrey,N)/Mod(a,N))));
    forstep(r = if(parity[a],1,2), k\2, 2,
      if(disjoint && r < 3, next);
      if(2*r == k && a > b, next);
      for(g = 1, #tiers,
        my([s,t] = tiers[g], symmetric = 2*r == k && a == b);
        if(symmetric && s > t, next);
        my(left = ep_factors(shapes[a][s],r), right = ep_factors(shapes[b][t],k-r));
        for(i = 1, #left, for(j = if(symmetric && s == t,i,1), #right,
          if(disjoint && !ep_disjoint_factors(left[i],right[j],ds),next);
          listput(pending, [1,left[i],right[j]]);
          if(#pending == block,
            state = ep_extend(state,pending,target,last,m,zeta,~cache);
            if(type(state[3]) == "t_MAT", return(state));
            pending = List();
          );
        ));
      );
    );
    if(#pending,
      state = ep_extend(state,pending,target,last,m,zeta,~cache);
      if(type(state[3]) == "t_MAT", return(state));
      pending = List();
    );
  );
  state;
}

\\ Select a minor at a prime splitting all three quadratic cyclotomic orders.
\\ In the basis (1,t), t^2 = trace*t - 1. Use rational block arithmetic for
\\ the exact solve and the final check at *all* Sturm rows.
ep_quadratic_search(N,k,conrey,labels,catalog,tiers,state,target,m,block) = {
  my(prime = 1000000009, unit = Mod(1,prime), root_trace = -polcoef(polcyclo(m),1));
  my(root = (root_trace + sqrt(unit*(root_trace^2-4)))/2);
  my(reduced = [state[1], subst(lift(state[2]),'t,root)*unit, 0]);
  my(rhs = subst(lift(target),'t,root)*unit);
  reduced = ep_search_columns(N,k,conrey,labels,catalog,tiers,reduced,rhs,m,root,block);
  if(type(reduced[3]) != "t_MAT", return(0));
  my(rows = matindexrank(reduced[2])[1], terms = reduced[1], n = #terms);
  my(last = matsize(target)[1]-1, cache = Map(), zeta = ep_root(m));
  my(P = lift(Mat(vector(n,i,ep_column(terms[i],last,m,zeta,~cache)))));
  my(U = subst(P,'t,0), V = subst(P,'t,1)-U);
  my(A = vecextract(U,rows,".."), B = vecextract(V,rows,".."));
  my(C = subst(lift(target),'t,0), D = subst(lift(target),'t,1)-C);
  my(Y = matsolve(matconcat([A,-B; B,A+root_trace*B]),
                  matconcat([vecextract(C,rows,".."); vecextract(D,rows,"..")])));
  my(x0 = vecextract(Y,[1..n],".."), x1 = vecextract(Y,[n+1..2*n],".."));
  if(U*x0-V*x1 != C || V*x0+(U+root_trace*V)*x1 != D, return(0));
  [terms, [;], x0+zeta*x1];
}

ep_search(N, k, conrey, labels, catalog, tiers, state, target, m, zeta, block) = {
  if((m == 4 || m == 6) && matsize(target)[2] >= 12,
    my(fast = iferr(ep_quadratic_search(N,k,conrey,labels,catalog,tiers,state,target,m,block),
                      err, 0, errname(err)=="e_INV"));
    if(type(fast) == "t_VEC", return(fast));
  );
  ep_search_columns(N,k,conrey,labels,catalog,tiers,state,target,m,zeta,block);
}

ep_basis(N, k, {conrey=1}, {allow_translates=1}, {prefer_certifiable=0}) = {
  my(labels = ep_characters(N));
  if(type(k) != "t_INT" || k < 2, error("weight must be an integer >= 2"));
  if(type(conrey) != "t_INT" || conrey < 1 || conrey > N || gcd(conrey,N) != 1,
    error("invalid Conrey label for level ", N));
  my(NK = [N,k,Mod(conrey,N)], dim = mfdim(NK,1), last = mfsturm([N,k]));
  my(character_order = znorder(NK[3]));
  if(!dim, return(ep_result(N,k,conrey,last,character_order,0,[[],[;],[;]])));

  \\ First try factors defined over Q(chi). Adjoining -1 changes no field.
  my(G = znstar(N,1), exponent = if(#G.cyc,G.cyc[1],1));
  my(m = gcd(exponent,lcm(2,character_order)), zeta = ep_root(m));
  my(target = ep_target(mfinit(NK,1), last, m, zeta));
  my(catalog = ep_catalog(N,G,labels,m), block = max(32,min(256,dim)));
  \\ For a principal target, Lean checks cancellation for sums of products
  \\ of conductor-one dilations at every denominator divisor.
  if(prefer_certifiable && conrey == 1 && k >= 4,
    my(unit_catalog = ep_catalog(N,G,[1],1));
    my(easy = ep_search_columns(N,k,1,[1],unit_catalog,[[1,1]],[[],[;],0],target,m,zeta,block));
    if(type(easy[3]) == "t_MAT",return(ep_result(N,k,conrey,last,m,dim,easy)));
  );
  if(prefer_certifiable && k >= 6 && conrey != 1,
    my(easy = ep_search_columns(N,k,conrey,labels,catalog,[[1,1]],[[],[;],0],target,m,zeta,block,1));
    if(type(easy[3]) == "t_MAT",return(ep_result(N,k,conrey,last,m,dim,easy)));
  );
  my(state = ep_search(N,k,conrey,labels,catalog,[[1,1]],[[],[;],0],target,m,zeta,block));
  if(type(state[3]) == "t_MAT", return(ep_result(N,k,conrey,last,m,dim,state)));
  while(m != exponent,
    my(next_order = m*factor(exponent/m)[1,1]);
    my(eligible = select(a -> Mod(a,N)^next_order == 1, labels));
    catalog = ep_catalog(N,G,eligible,m);
    zeta = ep_root(next_order);
    target = ep_embed(target,m,next_order,zeta);
    state[2] = ep_embed(state[2],m,next_order,zeta);
    m = next_order;
    state = ep_search(N,k,conrey,labels,catalog,[[1,2],[2,1],[2,2]],state,target,m,zeta,block);
    if(type(state[3]) == "t_MAT", return(ep_result(N,k,conrey,last,m,dim,state)));
  );

  \\ Products span modulo the Eisenstein space. At p = 1 mod N the operator
  \\ T_p - (1+p^(k-1)) kills that space and is invertible on cusp forms.
  my(rankP = #state[1]);
  if(!allow_translates,
    my(joint = if(rankP, matrank(matconcat([state[2],target])), dim));
    error("same-level products represent ", rankP+dim-joint, " of ", dim, " cusp dimensions"));
  my(p = N+1, independent = state[1], pending, cache = Map());
  while(!isprime(p), p += N);
  forstep(start = 1, rankP, block,
    my(n = min(block,rankP-start+1));
    pending = vector(n, i, my(term = independent[start+i-1]); [p,term[2],term[3]]);
    state = ep_extend(state,pending,target,last,m,zeta,~cache);
    if(type(state[3]) == "t_MAT", return(ep_result(N,k,conrey,last,m,dim,state)));
  );
  error("product span failed the final Sturm check for ", NK);
}

\\ Each [scalar,F,H,[a,b,d]] is the literal product
\\ scalar * F((a*z+b)/d) * H((a*z+b)/d).
ep_terms(R, j) = {
  my(products = mapget(R,"products"), X = mapget(R,"coordinates"), terms = List());
  if(type(j) != "t_INT" || j < 1 || j > matsize(X)[2], error("invalid basis index"));
  for(i = 1, #products,
    my(c = X[i,j], [p,F,H] = products[i]);
    if(!c, next);
    if(p == 1, listput(terms, [c,F,H,[1,0,1]]); next);
    listput(terms, [c*p^(F[1]+H[1]-1),F,H,[p,0,1]]);
    for(b = 0, p-1, listput(terms, [c/p,F,H,[1,b,p]]));
  );
  Vec(terms);
}

\\ Fourier matrix through q^last in the original one-based product order.
ep_product_matrix(R, last) = {
  if(type(last) != "t_INT" || last < 0, error("last must be a nonnegative integer"));
  my(terms = mapget(R,"products"), m = mapget(R,"field_order"), cache = Map());
  if(!#terms, return([;]));
  my(zeta = ep_root(m));
  Mat(vector(#terms,i,ep_column(terms[i],last,m,zeta,~cache)));
}

\\ Expand the returned formulas at infinity through q^last, one form per column.
ep_qexp(R, last) = {
  ep_product_matrix(R,last) * mapget(R,"coordinates");
}

\\ Transport an entire basis by a field automorphism. The output columns
\\ retain the source ordering, including for a conjugate character.
ep_conjugate(R, power) = {
  my(N = mapget(R,"level"), a = mapget(R,"conrey"), order = znorder(Mod(a,N)));
  if(type(power) != "t_INT" || gcd(power,order) != 1,
    error("power must be an integer coprime to the character order"));
  my(m = mapget(R,"field_order"), e = power % order);
  while(gcd(e,m) != 1, e += order);
  my(terms = mapget(R,"products"), X = mapget(R,"coordinates"));
  for(i = 1, #terms, for(j = 2, 3, for(h = 2, 3,
    my(ch = terms[i][j][h]);
    if(ch[1] > 1, terms[i][j][h][2] = lift(Mod(ch[2],ch[1])^e));
  )));
  if(m > 2, X = subst(lift(X), 't, ep_root(m)^e));
  mapput(R,"conrey",if(N == 1,1,lift(Mod(a,N)^e)));
  mapput(R,"products",terms);
  mapput(R,"coordinates",X);
  R;
}
