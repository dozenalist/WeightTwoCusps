# On-demand product certificates

Run one query from the package root with PARI/GP on the path. The following requests an upper triangular basis for weight 3, level 8 and Conrey label 3, including 100 Fourier coefficients per vector.

```sh
CUSP_BASIS_REQUEST=8,3,3,1,0,100 gp -fq -s 256M Eisenstein/scripts/cusp_basis/request.gp
```

The six fields are level, weight, Conrey label, upper triangular flag, integral flag and coefficient count. Both flags take values 0 and 1. On Unix the script also accepts six decimal lines on standard input. In PowerShell use the adapter to run a native GP executable or GP in the default WSL distribution. Set `CUSP_BASIS_WSL_DISTRO` to select a different distribution.

```powershell
@('8','3','3','1','0','100') | powershell.exe -NoProfile -ExecutionPolicy Bypass -File Eisenstein/scripts/cusp_basis/Invoke-Pari.ps1
```

## Search and verification roadmap

1. **Choose products.** Compute the requested cusp space in PARI, then call `ep_basis(N,k,a,0,1)`. For the principal character, first try conductor-one factors and their dilations, including corrected weight two. Lean can check cancellation of the weighted sum at every denominator divisor for these factors. For nonprincipal characters, first try pairs of weights at least three whose denominator supports are disjoint. If the preferred products do not span, search the full catalogue of primitive character pairs and dilations at the given level. Keep independent columns over the exact cyclotomic field. The search checks the resulting combinations against the full PARI cusp basis through the Sturm bound, including the constant term. It admits weight at least two and requires ordinary products at the given level to span the requested space.
2. **Select Fourier degrees.** Scan the coefficient rows in ascending degree and keep the first independent rows. For `+upper_triangular`, right multiply product coordinates and Fourier columns by the inverse pivot minor. Each column vanishes at all degrees below its pivot. The coefficient matrix with forms as rows and increasing Fourier degrees as columns is upper triangular.
3. **Clear denominators.** For `+integral`, the supported factors have integer-valued characters and the product coordinates must be rational. The positive-degree coefficients of each factor are integer divisor sums, including after dilation and weight-two correction. Its constant denominator therefore clears the entire factor. For each basis column choose the least positive scale making every term an integer multiple of the product of its two cleared factors. This proves all-degree integrality arithmetically and can give a proper sublattice of the lattice of integral cusp forms. Column scaling preserves pivot degrees. An unsupported factor or scalar produces an error.
4. **Pass witnesses to Lean.** Return one JSON record. The tactic needs analytic membership, a dimension upper bound and a checked left inverse to turn candidate formulas into a basis. PARI supplies the arithmetic data. Each Lean theorem used for these obligations controls its own mathematical scope.
5. **Check a regression.** Run `python3 Eisenstein/scripts/cusp_basis/test_request.py`. It compares all 100 coefficients of a two-dimensional upper triangular basis with independent expansions of Δ and E₄, checks scaled product coefficients and pivot inverses, and exercises empty spaces, cyclotomic coordinates, zero requested coefficients and invalid requests.

## JSON format

The record has version 1, echoes the six request fields, and includes `dimension`, `sturm_bound` and `field_order`. Exact scalars are constant-first lists of pairs of decimal strings giving rational numerators and positive denominators in the cyclotomic power basis. The empty list denotes zero.

| Field | Meaning |
| --- | --- |
| `products` | Ordinary products `[1,F,H]` in the order used by sparse columns. A factor is `[weight,[conductor,α],[conductor,β],dilation]` with Conrey labels α on the weighted divisor and β on the complementary divisor. |
| `coordinates[j]` | Nonzero pairs `[oneBasedProductID,scalar]` for basis vector j. |
| `pivot_rows` | Increasing Fourier degrees. Positive in every nonempty cusp space. |
| `pivot_coeffs`, `pivot_inverse` | The coefficient minor (rows are degrees, columns are forms) and its inverse. |
| `prefixes[j]` | Coefficients of vector j in degrees 0 through count−1. |
| `characters` | Character data for the target and every returned factor. Exponents run from residue 0 to level−1. A nonunit has exponent −1. |
| `factor_denominators[i]` | Positive decimal strings for the two denominators clearing product i’s factors. |
| `factor_constant_numerators[i]` | Signed decimal strings giving the two cleared constant terms. |
| `integral_scales[j]` | Positive decimal integer multiplying column j after any triangularization. |
| `integral_multipliers[j]` | Sparse pairs `[oneBasedProductID,signedDecimalInteger]` expressing the scaled column in cleared products. |

The integrality fields are empty without the integral flag. A zero-dimensional response has empty basis arrays. Search failures and invalid inputs exit with nonzero status.
