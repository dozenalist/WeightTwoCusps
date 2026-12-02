\\ From the repository root: gp -fq -s 256M Eisenstein/scripts/benchmark.gp
iferr(read("Eisenstein/scripts/eisenstein_product_basis.gp"), err, print(err); quit(1));

ep_benchmark_case(N,k,a) = {
  my(started = getwalltime(), R = ep_basis(N,k,a), elapsed = getwalltime()-started);
  my(last = mapget(R,"sturm_bound")+7, m = mapget(R,"field_order"));
  my(S = mfinit([N,k,Mod(a,N)],1), actual = ep_qexp(R,last));
  if(mapget(R,"dimension") != mfdim(S) || actual != ep_target(S,last,m,ep_root(m)),
    error("basis reconstruction failed for ", [N,k,a]));
  print([N,k,a,mfdim(S),#mapget(R,"products"),elapsed]);
}

ep_benchmark() = {
  print("PARI ",version(), "  [level, weight, Conrey, dimension, retained products, wall ms]");
  ep_benchmark_case(1,100,1);
  ep_benchmark_case(11,3,2);
  ep_benchmark_case(17,4,1);
  ep_benchmark_case(54,4,1);
  ep_benchmark_case(54,8,1);
  ep_benchmark_case(100,4,1);
  ep_benchmark_case(65,7,27);
  ep_benchmark_case(91,5,17);
}

iferr(ep_benchmark(), err, print(err); quit(1));
quit(0);
