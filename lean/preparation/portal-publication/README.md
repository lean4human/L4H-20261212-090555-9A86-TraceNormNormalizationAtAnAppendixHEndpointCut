# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Full trace-norm normalization at an Appendix H endpoint cut

## Original statement

    Verify that the selected endpoint cut, at $t=M$, has full trace-norm cost $(4/A)\|C_{1,m,M}\|_1$, where $C_{1,m,M}$ has kernel $[1-i(u+v)]^{-1}$ on $(0,m)\times(0,M)$. Here the cost is the full trace norm of the two deleted off-diagonal blocks.

## Source or original work

    loning, Trureturing Books, issue 10057, 2026. Third checklist item, the mathematical verification at an actual Appendix H endpoint cut.

## Definitions and assumptions

    In the scaled coordinate on a half-window $(0,A/4)$, the Appendix H reference kernel is $(2/A)[1-i(t-t')]^{-1}$. Take $0<\ell\le 1$ and let $n$ be either $\lfloor(\log A-\log 2)/\ell\rfloor$ or $\lfloor\log A/\ell\rfloor$. Put $z_j=e^{-j\ell/2}$ and $h=\sqrt{\log(eA)/A}$. For sufficiently large $A$, choose the last ordinary edge satisfying $z_*\ge 10h$. Its endpoint side has length $m=Az_*^2/4$ and the remainder has length $M=A(1-z_*^2)/4$.

## Source attribution

Authors: loning

Location: Third checklist item, the mathematical verification at an actual Appendix H endpoint cut. 核对清单第三项，在附录 H 的实际端点切割处验证归一化。

loning supplied the subsequent written proof in the same issue thread. True cell-edge cuts in Omega Unification Appendix H, from the scaling of the reference kernel through the endpoint discard estimate. loning 在同一议题的后续评论中给出了书面证明。欧米伽统一附录 H 的实际格边切割一节，从参考核的坐标缩放到实际端点舍弃边的估计。

Previous manuscript commit: `a0c48ff149eb65386e022534c27dd68a40cf9174`

## 中文题面

验证在 $t=M$ 的这一端点切割的完整迹范数代价为 $(4/A)\|C_{1,m,M}\|_1$，其中 $C_{1,m,M}$ 在 $(0,m)\times(0,M)$ 上的核为 $[1-i(u+v)]^{-1}$。代价指删除的两个非对角块合在一起的完整迹范数。
