\\ One exact JSON response per process. Run from the package root.
iferr(read("Eisenstein/scripts/eisenstein_product_basis.gp"),err,print(err);quit(1));
iferr(read("Eisenstein/scripts/cusp_basis/certificate.gp"),err,print(err);quit(1));

cb_decimal(s) = {
  my(bytes = Vec(Vecsmall(s)));
  if(!#bytes || vecmin(bytes)<48 || vecmax(bytes)>57,
    error("request fields must be unsigned decimal integers"));
  fromdigits(apply(x -> x-48,bytes));
}

cb_request() = {
  my(native = getenv("CUSP_BASIS_REQUEST"));
  my(lines = if(type(native)=="t_STR",strsplit(native,","),readstr("/dev/stdin")));
  if(#lines != 6,error("expected level, weight, Conrey label, upper flag, integral flag, count"));
  my([N,k,a,upper,integral,count] = apply(cb_decimal,lines));
  print(cb_certificate(N,k,a,upper,integral,count));
}

iferr(cb_request(),err,print(err);quit(1));
quit(0);
