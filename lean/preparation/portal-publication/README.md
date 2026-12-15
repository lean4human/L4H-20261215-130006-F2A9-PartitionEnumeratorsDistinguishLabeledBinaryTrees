# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Partition enumerators distinguish labeled full binary rooted trees

## Original statement

    Let $(P,\omega)$ and $(Q,\eta)$ be finite labeled posets whose undirected Hasse diagrams are trees. Each poset has a unique minimal element, and each element has exactly zero or two children. A child of $a$ is an element that covers $a$.
    
    Does equality $K_{(P,\omega)}(\mathbf{x})=K_{(Q,\eta)}(\mathbf{x})$ always imply the existence of a poset isomorphism $P\to Q$ preserving the strict or weak marking of every cover?

## Source or original work

    Jean-Christophe Aval, Karimatou Djenabou, and Peter R. W. McNamara, Quasisymmetric functions distinguishing trees, Algebraic Combinatorics, volume 6, issue 3, 2023, pages 595–614. Section Five, subsection One, journal page six hundred eleven, third bullet, the binary tree case of Conjecture One dot Three.

## Definitions and assumptions

    For either poset, use $P$ for its underlying order and $\omega$ for its labeling. The labeling is a bijection $\omega\colon P\to\{1,\ldots,|P|\}$. A cover $a\lessdot_P b$ is strict when $\omega(a)>\omega(b)$ and weak when $\omega(a)<\omega(b)$. The two covers from a parent may have different markings.
    
    A $(P,\omega)$-partition is a map $f\colon P\to\mathbb{Z}_{>0}$ with $f(a)\le f(b)$ on every cover $a\lessdot_P b$ and $f(a)<f(b)$ on every strict cover. Define
    $$
    K_{(P,\omega)}(\mathbf{x})=\sum_f\prod_{i\ge 1}x_i^{|f^{-1}(i)|},
    $$
    where the sum ranges over all such maps and equality is coefficientwise.
