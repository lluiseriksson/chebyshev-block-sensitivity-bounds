# All-Degree Block-Sensitivity, Sensitivity, and Approximate-Degree Bounds via Double Shifted-Chebyshev Zero-Counting

Dual-layer formal verification package (standalone pure-`Init` **Lean 4.36.0** + AST-audited zero-float exact-$\mathbb{Q}$ Python) accompanying:

> **Improved All-Degree Block-Sensitivity, Sensitivity, and Approximate-Degree Bounds via Double Shifted-Chebyshev Zero-Counting**

## Main Unconditional All-$d$ Theorems

For every non-constant Boolean function $f : \{0, 1\}^N \to \{0, 1\}$:

1. **Exact Degree vs. Block Sensitivity (all $d = \deg(f) \ge 1$):**
   $$\operatorname{bs}(f) \le c_* \cdot \deg(f)^2 + 1, \qquad c_* = \left(\frac{\sqrt{2} - 1 + \sqrt{7 - 2\sqrt{2}}}{\pi}\right)^2 = 0.611489638\ldots$$
   Improves Wellens (2022, *Discrete Analysis* 2022:20, $\sqrt{2/3} \approx 0.81650$) by **$-25.11\%$** across all degrees $d \ge 4$, and Proskurin (2021, $\approx 0.86038$) by **$-28.93\%$**.

2. **Huang's Sensitivity Conjecture Constant (all non-constant $f$):**
   $$\operatorname{bs}(f) \le c_* \cdot s(f)^4 + 1 \approx 0.61149\,s(f)^4 + 1$$
   (improving Wellens 2022's $\sqrt{2/3}\,s(f)^4 + \frac{1}{2}$ by **$-25.11\%$**).

3. **Unified $\varepsilon$-Approximate Degree & Quantum Query Complexity (all $\varepsilon \in [0, 1/2)$, all $d \ge 1$):**
   $$\operatorname{bs}(f) \le c_*(\varepsilon)\,\widetilde{\deg}_\varepsilon(f)^2 + C(\varepsilon),$$
   and specifically at the standard bounded-error threshold $\varepsilon = 1/3$:
   $$\operatorname{bs}(f) \le c_*(1/3)\,\widetilde{\deg}_{1/3}(f)^2 + 2 \approx 3.24817\,\widetilde{\deg}_{1/3}(f)^2 + 2, \qquad Q_{1/3}(f) \ge 0.27743\sqrt{\operatorname{bs}(f) - 2},$$
   improving Proskurin (2021, $\sqrt{101/6} \approx 4.10284$) by **$-20.83\%$** and Nisan–Szegedy (1994, $6.0$) by **$-45.86\%$**.

## Verification Layers

### Layer 1: AST-Audited Zero-Float Exact-$\mathbb{Q}$ Python (`verify_m10_zero_float.py`)
```bash
python3 verify_m10_zero_float.py
pytest -v test_m10_verify.py
```

### Layer 2: Standalone Pure-`Init` Lean 4.36.0 (`ChebyshevBlockSensitivity.lean`)
```bash
lean -DwarningAsError=true -o ChebyshevBlockSensitivity.olean ChebyshevBlockSensitivity.lean
LEAN_PATH=. lean AuditAxioms.lean
```
Zero Mathlib, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.
