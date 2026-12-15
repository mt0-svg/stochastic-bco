\\ The moment factor Lambda_q of item 3 of the sampler (Appendix D of the paper): the coefficients c*_{q,k}, the
\\ least Gamma^LP_q(a*) with sum_k c*_{q,k} Gamma^(-k/(2q)) a*^(k/2-1) <= 2q - q(2q-1) a* at a* = 10^-6, the least
\\ Gamma^B_q with sum_k c*_{q,k} Gamma^(-k/(2q)) <= q, and Lambda_q = (Gamma^LP_q Gamma^B_q)^(1/(2q)) 8 q^(1/2)/75^(1/2);
\\ the paper uses the row q = 12.
\\ Run: gp -q < moments.gp > moments.out
default(realprecision, 60);

\\ c*_{q,k}: j = 1 gives q at k = 2; j >= 2: |B|^j <= (2|Phi|u + u^2)^j = sum_i C(j,i) 2^i |Phi|^i u^(2j-i).
cstar(q) = {
  my(c = vector(2*q));
  c[2] += q;
  for (j = 2, q, for (i = 0, j, c[2*j - i] += binomial(q, j)*binomial(j, i)*2^i));
  c
};
\\ least Gamma with sum_k c_k Gamma^(-k/(2q)) w_k <= rhs, by bisection on log Gamma (the left side decreases in Gamma)
leastG(c, q, w, rhs) = {
  my(g(L) = sum(k = 2, 2*q, c[k]*exp(-L*k/(2*q))*w[k]) - rhs, lo = -50., hi = 400.);
  if (g(lo) <= 0, return(exp(lo)));
  for (it = 1, 300, my(mid = (lo + hi)/2); if (g(mid) > 0, lo = mid, hi = mid));
  exp(hi)
};
\\ the bound of the recursion at a*: sum_k c_k Gamma^(-k/(2q)) a*^(k/2-1) <= 2q - q(2q-1) a*
GLP(q, astar) = leastG(cstar(q), q, vector(2*q, k, if (k >= 2, astar^(k/2 - 1), 0)), 2*q - q*(2*q - 1)*astar);
\\ the bound of the batch step: sum_k c_k Gamma^(-k/(2q)) <= q
GB(q) = leastG(cstar(q), q, vector(2*q, k, if (k >= 2, 1, 0)), q);
astar = 10.^-6;
LamB(q) = (GLP(q, astar)*GB(q))^(1/(2*q))*8*sqrt(q)/sqrt(75);

print("Constants at a* = 10^-6.");
print("  closed limits: c*_{q,2} = q(2q-1); Gamma^LP_q -> (q - 1/2)^q as a* -> 0; Gamma^B_q >= (2q-1)^q (its k = 2 term alone)");
print("  q | p | c*_{q,2} | Gamma^LP_q(a*) | (q-1/2)^q | Gamma^B_q | (2q-1)^q | Lambda_q");
{
for (q = 1, 20,
  my(c = cstar(q));
  print("  ", q, " | ", 2*q, " | ", c[2], " | ", precision(GLP(q, astar), 5), " | ", precision((q - 1/2)^q*1., 5), " | ",
        precision(GB(q), 5), " | ", precision((2*q - 1)^q*1., 5), " | ", precision(LamB(q), 5)));
}
print("  check: sum of the coefficients of cstar is q + sum_{j>=2} C(q,j) 3^j = 4^q - 1 - 2q (q = 1..6): ", vector(6, q, vecsum(cstar(q)) == 4^q - 1 - 2*q));
print("  check against the scalar expansion of E(Phi - u xi)^4, xi centred: coefficients of u^2, u^3, u^4 are 6, 4, 1; cstar(2) = ", cstar(2));

