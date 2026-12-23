# Teorema #30 de MILO — Cota inferior arquimediana de la suma en la rama baja (`rama_baja_cota_suma`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Fuente en MILO / MILO source:** `FORMAL/CotasRamaBaja.lean` (líneas 18–22, Bloque Base $N_1$--$N_2$)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar `[propext, Classical.choice, Quot.sound]` / `[propext]`) + SymPy 1.14.0 (`ALL_OK`).

---

## Español — Enunciado y alcance

Dentro del programa MILO sobre el cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, nueve entradas distintas y primitivas, ocho sumas mágicas iguales), el **Teorema #30 (`rama_baja_cota_suma`)** establece el primer eslabón arquimediano de la cadena de acotación de la rama baja en `FORMAL/CotasRamaBaja.lean`:

> **Teorema #30 (`CuadradosMagicos3x3.rama_baja_cota_suma`).** Para cualesquiera $R, f, R_1, M, S \in \mathbb{Z}$, si $R + f R_1 = 2M$, $M \neq 0$ y $S \mid M$, entonces
> $$2|S| \le |R + f R_1|.$$

### Motores estructurales certificados en este paquete

1. **`cota_suma_igualdad_y_salto_30`:** demuestra que $2|S| = |R + f R_1| \iff |S| = |M|$ y que en todo múltiplo propio ($|S| < |M|$) la cota se duplica automáticamente a $4|S| \le |R + f R_1|$.
2. **`cota_suma_triangulo_y_norma_30`:** acopla `#30` con la desigualdad triangular y con $|R| < P$ para obtener $2|S| \le |R| + |f|\cdot|R_1| < P + |f|\cdot|R_1|$.
3. **`puente_divisibilidad_a_cota_30`:** puente completo desde la divisibilidad cruzada $MT = \mathrm{sgn}\cdot HS$ con $\gcd(S, T) = 1$ (Teorema `#29`) hasta $S \mid M$ y $2|S| \le |R + f R_1|$.
4. **`puente_cadena_rama_baja_30`:** enlaza `#30` con la cadena completa de la rama baja hasta $2|S| \le B$, $f|R_1| - B \le |R|$ y $I^2 < 2P(P - f|R_1| + B)$.
5. **`necesidad_y_testigos_teorema_30`:** contraejemplos enteros exactos para la necesidad de $M \neq 0$ y $S \mid M$, junto con testigos de igualdad ($2|S|$) y salto ($4|S|$).
6. **`teorema_30_maestro`:** unifica `#30` con sus motores estructurales.

**Delimitación honesta:** este teorema forma parte de la base formal de los niveles $N_1$--$N_2$ y sirve de herramienta en $N_3$; no cierra por sí solo el Nivel 3 ($N_3$) ni el problema general $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English — Statement and Scope

Within the MILO research program on the $3 \times 3$ magic square of nine strictly positive distinct primitive perfect squares ($+z^2 > 0$, eight equal magic sums), **Theorem #30 (`rama_baja_cota_suma`)** proves the core Archimedean lower bound of the low-branch chain in `FORMAL/CotasRamaBaja.lean`:

> **Theorem #30 (`CuadradosMagicos3x3.rama_baja_cota_suma`).** For all $R, f, R_1, M, S \in \mathbb{Z}$, if $R + f R_1 = 2M$, $M \neq 0$, and $S \mid M$, then
> $$2|S| \le |R + f R_1|.$$

In addition to the pure extract (`Teorema30RamaBajaCotaSuma.lean`), the Lake target `Teorema30RamaBajaCotaSumaVerificado.lean` certifies five structural extensions: exact equality criterion $|S|=|M|$ and proper-multiple jump $4|S| \le |R+fR_1|$; triangle-inequality and norm coupling; full bridge from cross-divisibility $MT = \pm HS$ (Theorem #29); complete low-branch chain up to $I^2 < 2P(P - f|R_1| + B)$; and exact integer counterexamples/witnesses proving necessity and tightness.

**Honest scope:** this result is part of the foundational machinery closing Levels 1–2; it does not by itself close Level 3 ($N_3$) or the general $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete / Package Contents (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_30.pdf` / `Articulo_Cientifico_Teorema_30.tex`
2. `Demostracion_Completa_Teorema_30.pdf` / `Demostracion_Completa_Teorema_30.tex`
3. `README.md`
4. `Teorema30RamaBajaCotaSuma.lean`
5. `Teorema30RamaBajaCotaSumaVerificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`
