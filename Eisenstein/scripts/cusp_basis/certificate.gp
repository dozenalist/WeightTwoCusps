\\ Load after eisenstein_product_basis.gp. All row degrees are zero based;
\\ product identifiers in the sparse column vectors are one based.

cb_scalar(s) = {
  if(!s, return([]));
  my(P = lift(s));
  vector(poldegree(P,'t)+1,i,
    my(c = polcoef(P,i-1,'t)); [Str(numerator(c)),Str(denominator(c))]);
}

cb_character(N,a) = {
  my(G = znstar(N,1), chi = znconreylog(G,a), ord = znorder(Mod(a,N)));
  my(v = vector(N,i,my(e = chareval(G,chi,i-1)); if(e < 0,-1,ord*e)));
  Str("{\"level\":",N,",\"conrey\":",a,",\"order\":",ord,
      ",\"odd\":",zncharisodd(G,chi),",\"exponents\":",v,"}");
}

\\ In ascending degree order, keep the first row independent of those
\\ retained so far. Consequently a normalized pivot column vanishes at
\\ *every* earlier degree, including the degrees between two pivots.
cb_pivot_rows(A,bound) = {
  my(n = matsize(A)[2], echelon = vector(n), pivots = List());
  for(r = 1,bound+1,
    my(row = A[r,]);
    for(j = 1,n,
      if(!row[j],next);
      if(type(echelon[j]) == "t_VEC", row -= row[j]*echelon[j]; next);
      echelon[j] = row/row[j];
      listput(pivots,r);
      break;
    );
    if(#pivots == n,return(Vec(pivots)));
  );
  error("cusp coefficients through degree ",bound," have rank ",#pivots," < ",n);
}

cb_rational(x) = {
  my(P = lift(x));
  if(poldegree(P,'t) > 0,error("+integral needs rational product coordinates"));
  polcoef(P,0,'t);
}

\\ A cusp form has cuspidal square, and conversely. Search for its square
\\ among products whose factors have disjoint cusp support. Lean verifies
\\ the membership of those products and compares through the doubled Sturm bound.
cb_squares(N,k,a,A,m) = {
  my(bound = mfsturm([N,2*k]), target = matrix(bound+1,matsize(A)[2],i,j,
    sum(n=1,i,A[n,j]*A[i+1-n,j])));
  my(labels = select(x -> Mod(x,N)^m == 1,ep_characters(N)));
  my(catalog = ep_catalog(N,znstar(N,1),labels,m));
  my(state = ep_search_columns(N,2*k,lift(Mod(a,N)^2),labels,catalog,[[1,1]],
    [[],[;],0],target,m,ep_root(m),32,1));
  if(type(state[3]) != "t_MAT", return([[],[]]));
  my(X = state[3]);
  [state[1],vector(matsize(X)[2],j,
    my(used=select(i->X[i,j]!=0,[1..matsize(X)[1]]));
    vector(#used,h,[used[h],cb_scalar(X[used[h],j])]))];
}

\\ Every positive coefficient of a factor with real characters is integral,
\\ also for the corrected weight-two factor. The sole possible denominator
\\ is that of its constant term. Each returned D clears the full q-series.
cb_factor_den(F,m,zeta,~cache) = {
  for(i=2,3,
    my([level,label] = F[i]);
    if(level > 1 && lift(Mod(label,level)^2) != 1,
      error("+integral needs integer-valued factor characters: ",F[i]));
  );
  denominator(cb_rational(ep_factor_poly(F,0,m,zeta,~cache)));
}

cb_certificate(N,k,a,upper,integral,count) = {
  if(!N || k < 2 || !a || a > N || gcd(N,a) != 1,
    error("expected positive level, weight >= 2 and a Conrey unit label"));
  if(!setsearch([0,1],upper) || !setsearch([0,1],integral) || count < 0,
    error("expected flags 0 or 1 and a nonnegative coefficient count"));
  my(R = ep_basis(N,k,a,0,1));
  my(dim = mapget(R,"dimension"), bound = mapget(R,"sturm_bound"), m = mapget(R,"field_order"));
  my(products = [], coords = [], degrees = [], pivotcoeffs = [], dual = [], prefixes = []);
  my(characters = Set([[N,a]]), denoms = [], numerators = [], multipliers = [], scales = []);
  my(squares = [[],[]]);
  if(dim,
    my(zeta = ep_root(m), S = mfinit([N,k,Mod(a,N)],1));
    my(squareSearch = m > 2 && k >= 3 && k < 6);
    my(A = ep_target(S,max(max(bound,count-1),if(squareSearch,mfsturm([N,2*k]),0)),m,zeta),
       X = mapget(R,"coordinates"));
    if(A[1,] != vector(dim),error("nonzero cusp constant term"));
    my(rows = cb_pivot_rows(A,bound), minor = vecextract(A,rows,".."));
    if(upper,
      my(change = minor^(-1));
      X = X*change;
      A = A*change;
    );
    my(used = select(i -> X[i,] != vector(dim), [1..matsize(X)[1]]));
    products = vecextract(mapget(R,"products"),used);
    X = vecextract(X,used,"..");
    for(i=1,#products,for(f=2,3,for(h=2,3,
      characters = setunion(characters,[products[i][f][h]]))));
    if(integral,
      my(cache = Map());
      denoms = vector(#products,i,vector(2,f,cb_factor_den(products[i][f+1],m,zeta,~cache)));
      numerators = vector(#products,i,vector(2,f,Str(denoms[i][f] *
        cb_rational(ep_factor_poly(products[i][f+1],0,m,zeta,~cache)))));
      scales = vector(dim,j,lcm(vector(#products,i,
        denominator(cb_rational(X[i,j])/prod(f=1,2,denoms[i][f])))));
      for(j=1,dim, X[,j] *= scales[j]; A[,j] *= scales[j]);
      multipliers = vector(dim,j,
        my(indices = select(i -> X[i,j] != 0,[1..#products]));
        vector(#indices,h,
          my(i = indices[h], c = cb_rational(X[i,j])/prod(f=1,2,denoms[i][f]));
          if(type(c) != "t_INT",error("invalid integral multiplier"));
          [i,Str(c)]));
      denoms = vector(#products,i,vector(2,f,Str(denoms[i][f])));
      scales = apply(x -> Str(x),scales);
    );
    minor = vecextract(A,rows,"..");
    my(inverse);
    if(upper,
      for(j=1,dim,
        if(!minor[j,j],error("zero pivot"));
        for(r=1,rows[j]-1,if(A[r,j],error("nonzero before pivot")));
      );
      \\ The change of basis made the minor the identity; scaling only changes its diagonal.
      inverse = matdiagonal(vector(dim,j,1/minor[j,j])),
      inverse = minor^(-1);
    );
    coords = vector(dim,j,
      my(indices = select(i -> X[i,j] != 0,[1..#products]));
      vector(#indices,h,[indices[h],cb_scalar(X[indices[h],j])]));
    degrees = apply(r -> r-1,rows);
    pivotcoeffs = vector(dim,i,vector(dim,j,cb_scalar(minor[i,j])));
    dual = vector(dim,i,vector(dim,j,cb_scalar(inverse[i,j])));
    prefixes = vector(dim,j,vector(count,i,cb_scalar(A[i,j])));
    if(squareSearch,
      squares = cb_squares(N,k,a,A,m);
      for(i=1,#squares[1],for(f=2,3,for(h=2,3,
        characters = setunion(characters,[squares[1][i][f][h]])))));
  );
  my(ds = divisors(m), phi = polcyclo(m,'t));
  my(lower = vector(poldegree(phi),i,-polcoef(phi,i-1)));
  my(num = select(d -> d<m && moebius(m/d)==1,ds), den = select(d -> moebius(m/d)==-1,ds));
  my(charJSON = strjoin(vector(#characters,i,cb_character(characters[i][1],characters[i][2])),","));
  Str("{\"version\":1,\"level\":",N,",\"weight\":",k,",\"conrey\":",a,
    ",\"dimension\":",dim,",\"sturm_bound\":",bound,",\"field_order\":",m,
    ",\"upper_triangular\":",upper,",\"integral\":",integral,",\"count\":",count,
    ",\"products\":",products,",\"coordinates\":",coords,",\"pivot_rows\":",degrees,
    ",\"pivot_coeffs\":",pivotcoeffs,",\"pivot_inverse\":",dual,",\"prefixes\":",prefixes,
    ",\"characters\":[",charJSON,"],\"square_products\":",squares[1],",\"square_coordinates\":",squares[2],
    ",\"root_lower\":",lower,",\"root_num\":",num,",\"root_den\":",den,",\"factor_denominators\":",denoms,
    ",\"factor_constant_numerators\":",numerators,
    ",\"integral_scales\":",scales,",\"integral_multipliers\":",multipliers,"}");
}
