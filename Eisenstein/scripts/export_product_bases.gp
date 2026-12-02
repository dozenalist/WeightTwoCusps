\\ From the repository root with tmp/ present:
\\ gp -fq -s 256M Eisenstein/scripts/export_product_bases.gp
\\ The two JSONL files contain exact numbers, including arbitrarily large rationals.
\\ For one JSON record on stdout, set EP_EXPORT_CASE to level,weight,conrey.
\\ Set EP_EXPORT_PREFIX to choose the two output paths for a full catalogue.
iferr(read("Eisenstein/scripts/eisenstein_product_basis.gp"), err, print(err); quit(1));

ep_export_character(fd, N, a) = {
  my(G = znstar(N,1), chi = znconreylog(G,a), ord = znorder(Mod(a,N)));
  my(exponents = vector(N, i, my(e = chareval(G,chi,i-1)); if(e < 0,-1,ord*e)));
  filewrite(fd, Str("{\"level\":", N, ",\"conrey\":", a, ",\"order\":", ord,
    ",\"odd\":", zncharisodd(G,chi), ",\"exponents\":", exponents, "}"));
}

\\ Coefficients of 1, t, ... in Q[t]/Phi_m, each a decimal numerator/denominator.
ep_export_scalar(s) = {
  if(!s, return([]));
  my(P = lift(s));
  vector(poldegree(P,'t)+1,i,
    my(c = polcoef(P,i-1,'t)); [Str(numerator(c)),Str(denominator(c))]);
}

ep_export_matrix(M) = vector(matsize(M)[1],i,vector(matsize(M)[2],j,ep_export_scalar(M[i,j])));

\\ Only determinant-one matrices enter the boundary table. At infinity use I.
ep_cusp_rep(q,N) = {
  my(a=numerator(q), c=denominator(q));
  if(c==N,return(matid(2)));
  my([u,v,g]=gcdext(a,c));
  [a,-v;c,u];
}

ep_singular_cusp_reps(N,a) = {
  my(G=znstar(N,1), cond=znconreyconductor(G,znconreylog(G,a)));
  if(type(cond)=="t_VEC",cond=cond[1]);
  my(cusps=select(q-> (N/gcd(denominator(q),N/denominator(q)))%cond==0,mfcusps(N)));
  apply(q->ep_cusp_rep(q,N),cusps);
}

ep_cusp_entry(E,f,g) = {
  my(params, v=mfslashexpansion(E,f,g,0,1,&params));
  if(params[3]!=matid(2),error("non-unimodular cusp representative"));
  if(params[1],return(0)); \\ Expansion starts at a positive fractional exponent.
  my(s=v[1]);
  if(type(s)=="t_INT" || type(s)=="t_FRAC",return(s));
  if(type(s)!="t_POLMOD" || !poliscyclo(s.mod),
    error("cusp constant outside a cyclotomic field: ",s));
  s;
}

\\ Compute the boundary on the Eisenstein basis once per cusp. Exact Sturm
\\ coordinates then give the proposed boundary entries for all product columns,
\\ including Hecke translates. Lean must identify these entries analytically.
ep_boundary_matrix(R,P,target,reps) = {
  my(N=mapget(R,"level"), k=mapget(R,"weight"), a=mapget(R,"conrey"));
  my(m=mapget(R,"field_order"), bound=mapget(R,"sturm_bound"));
  my(E=mfinit([N,k,Mod(a,N)],3), basis=mfbasis(E));
  my(M=m, h=#reps, e=#basis, n=matsize(P)[2]);
  if(!e,return([M,matrix(h,n)]));
  my(bdry=matrix(h,e,i,j,ep_cusp_entry(E,basis[j],reps[i])));
  for(i=1,h,for(j=1,e,if(type(bdry[i,j])=="t_POLMOD", M=lcm(M,poliscyclo(bdry[i,j].mod)))));
  my(z=ep_root(M));
  bdry=matrix(h,e,i,j,my(s=bdry[i,j]); if(type(s)=="t_POLMOD", ep_embed(s,poliscyclo(s.mod),M,z),s));
  my(degrees=[1..bound+1], V=matconcat([ep_target(E,bound,m,ep_root(m)),vecextract(target,degrees,"..")]));
  my(rows=matindexrank(V)[1], Y=matsolve(vecextract(V,rows,".."),vecextract(P,rows,"..")));
  if(V*Y!=vecextract(P,degrees,".."),error("Sturm reconstruction of product columns failed"));
  my(B=bdry*ep_embed(vecextract(Y,[1..e],".."),m,M,z));
  if(B*ep_embed(mapget(R,"coordinates"),m,M,z)!=matrix(h,mapget(R,"dimension")),
    error("product combination has a nonzero cusp constant"));
  [M,B];
}

ep_export_basis(fd, N, k, a) = {
  my(R = ep_basis(N,k,a), bound = mapget(R,"sturm_bound"), dim = mapget(R,"dimension"));
  my(m = mapget(R,"field_order"), products = mapget(R,"products"), X = mapget(R,"coordinates"));
  my(coordinates = [], pivots = [], coeffs = [], dual = [], productcoeffs=[], M=m);
  my(reps=ep_singular_cusp_reps(N,a), boundary=vector(#reps,i,[]));
  if(dim,
    my(S = mfinit([N,k,Mod(a,N)],1), precision = bound+3);
    my(target = ep_target(S,precision,m,ep_root(m)), P=ep_product_matrix(R,precision), actual = P*X);
    if(actual != target || matsize(X) != [#products,dim],
      error("invalid product coordinates for ", [N,k,a]));
    my(A = vecextract(target, [1..bound+1], ".."));
    my(rows = Vec(matindexrank(A)[1]));
    if(#rows != dim, error("singular cusp coefficient matrix for ", [N,k,a]));
    pivots = vector(dim, i, rows[i]-1);
    my(minor = vecextract(A,rows,".."), inverse = minor^(-1));
    my(productminor=vecextract(P,rows,".."));
    if(productminor*X!=minor || inverse*minor!=matid(dim),error("invalid Fourier minor"));
    productcoeffs=ep_export_matrix(productminor);
    coeffs = ep_export_matrix(minor);
    dual = ep_export_matrix(inverse);
    my(data=ep_boundary_matrix(R,P,target,reps));
    M=data[1]; boundary=ep_export_matrix(data[2]);
    coordinates = vector(dim,j,
      my(entries = select(i -> X[i,j] != 0, [1..#products]));
      vector(#entries,h,[entries[h],ep_export_scalar(X[entries[h],j])]));
  );
  reps=apply(g->[g[1,1],g[1,2],g[2,1],g[2,2]],reps);
  my(record=Str("{\"level\":",N,",\"weight\":",k,",\"conrey\":",a,
    ",\"dimension\":",dim,",\"sturm_bound\":",bound,",\"field_order\":",m,
    ",\"products\":",products,",\"coordinates\":",coordinates,
    ",\"pivot_rows\":",pivots,",\"pivot_coeffs\":",coeffs,",\"pivot_inverse\":",dual,
    ",\"product_coeffs\":",productcoeffs,",\"cusp_representatives\":",reps,
    ",\"boundary_field_order\":",M,",\"cusp_constants\":",boundary,"}"));
  if(fd < 0,print(record),filewrite(fd,record));
}

ep_export_all({prefix = "tmp/ep"}) = {
  my(chars = fileopen(Str(prefix,"-characters.jsonl"),"w"));
  for(N=1,20, foreach(ep_characters(N), a, ep_export_character(chars,N,a)));
  fileclose(chars);
  my(forms = fileopen(Str(prefix,"-bases.jsonl"),"w"));
  for(k=3,12,
    for(N=1,20, foreach(ep_characters(N), a, ep_export_basis(forms,N,k,a)));
    print("Exported weight ", k);
  );
  fileclose(forms);
}

ep_export_main() = {
  my(request=getenv("EP_EXPORT_CASE"));
  if(type(request)!="t_STR",
    my(prefix=getenv("EP_EXPORT_PREFIX"));
    return(if(type(prefix)=="t_STR",ep_export_all(prefix),ep_export_all())));
  my(fields=strsplit(request,","));
  if(#fields!=3,error("EP_EXPORT_CASE expects level,weight,conrey"));
  my(v=apply(s->my(ds=Vecsmall(s)); if(!#ds || vecmin(ds)<48 || vecmax(ds)>57,
    error("EP_EXPORT_CASE expects decimal integers")); fromdigits(Vec(ds)-vector(#ds,i,48)),fields));
  ep_export_basis(-1,v[1],v[2],v[3]);
}

iferr(ep_export_main(), err, print(err); quit(1));
quit(0);
