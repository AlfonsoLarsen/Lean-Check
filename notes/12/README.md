# PolySeam · Medida efectiva para concatenaciones polinómicas

Versión privada en Lean 4.37.1 con Mathlib. El resultado principal está en [Effective.lean](PolySeam/Effective.lean). [Run.lean](Run.lean) muestra cómo obtener una cota concreta sin construir un entero de tamaño impracticable.

## Qué queda demostrado

Sea $b\ge 2$ una base entera común y sea $(f_i)_{i\in I}$ una familia finita de polinomios racionales de grado positivo. Se supone que cada $f_i(n)$ es un entero positivo para todo entero $n\ge 1$ y que los pares $(\deg f_i,\operatorname{lc} f_i)$ son distintos. Se admiten bases que son potencias perfectas y tramos iniciales con repeticiones o descensos. Sea $x_i$ la concatenación en base $b$ de los bloques $f_i(1), f_i(2),\ldots$ sin ceros de relleno, tras el separador de la parte entera cero.

**El algoritmo calcula un entero positivo $K$ a partir de $b$, del grado máximo $D$ y de los coeficientes racionales de la familia.** Para todo polinomio entero no nulo $P$ en esas variables con grado total a lo sumo $D$ y para todo real $H\ge 2$ que acote los valores absolutos de sus coeficientes se tiene

$$
\frac{1}{H^K}<|P((x_i)_i)|.
$$

El orden de los cuantificadores importa. El algoritmo fija $K$ antes de recibir $P$ o $H$. Las hipótesis de admisibilidad de la familia se usan en la demostración. Ejecutar el programa sobre una tabla arbitraria no certifica esas hipótesis.

| Declaración en PolySeam | Garantía |
| --- | --- |
| [effectiveK](PolySeam/Effective.lean) | Función ejecutable de la base, el grado de prueba, los grados de entrada y las tablas de coeficientes |
| [effectiveK_pos](PolySeam/Effective.lean) | Positividad bajo las hipótesis del teorema, también si $D=0$ |
| [polynomialConcat_measure_effective](PolySeam/Effective.lean) | Desigualdad con el resultado de la función en el exponente |
| [polynomialConcat_measure_power](PolySeam/EffectivePower.lean) | Desigualdad con el exponente admisible, algo mayor, $b^E$ |
| [SquareTriangle.measure_power](PolySeam/EffectivePower.lean) | Especialización a cuadrados y triangulares, para toda base y todo grado de prueba |
| [polynomialConcat_measure](PolySeam/Measure.lean) | Primera demostración de existencia, conservada para comparación |

## Uso y límites

La entrada ejecutable usa un tipo finito con igualdad decidible, por ejemplo `Fin r` o `Bool`. El argumento `d i` es el grado del polinomio $i$ y `a i j` es su coeficiente de $X^j$, desde $j=0$ hasta $d_i$. El teorema los identifica con `natDegree` y `coeff` de los polinomios originales. Los datos no requieren un umbral aportado por el usuario.

La función `effectiveCode b D d a` devuelve la descripción exacta del exponente. Para un resultado `c`, el campo calculado `c.value` expande el entero $K$. Puede superar ampliamente la memoria disponible. **Usar `c.index` para obtener $E$** y escribir $K_{\rm adm}=b^E$. [Code.value_le](PolySeam/EffectivePower.lean) demuestra que $K\le b^E$. En familias grandes, la propia enumeración de palabras también puede resultar costosa. No se afirma optimalidad ni una cota de tiempo práctica.

Después de la compilación se pueden ejecutar los ejemplos y repetir el caso decimal con aritmética racional de Python 3.

```bash
lake env lean Run.lean
python3 check_pair.py
```

### Ejemplo decimal

Para $f_0(n)=n^2$, $f_1(n)=n(n+1)/2$, $b=10$ y $D=2$, el programa devuelve $B=97104$, $L=100$, $R=6$ y $J=703$. Aquí $L$ mide la precisión del certificado y $R$ es el radio de los desplazamientos. $J=1+26+26^2$ cuenta todas las palabras de la caja, incluidas las de longitud menor. Es una cota superior que el programa utiliza para el número de términos del grupo.

El exponente admisible en formato compacto es $10^E$, con

```text
E = 100940313412157894252082795448321335655908669837746
```

El teorema formal usa la expresión `(SquareTriangle.code 10 2).index`. La cifra se obtiene por ejecución y se contrasta con [check_pair.py](check_pair.py), que usa raíces cuadradas enteras y fracciones exactas. El registro de ejecución se distingue de una prueba en el núcleo de la igualdad con el literal decimal. La mejora específica $K=31$ del manuscrito sigue fuera de esta formalización.

## Argumento efectivo

1. [EffectivePrefix](PolySeam/EffectivePrefix.lean) y [StreamFromCoeffs](PolySeam/StreamFromCoeffs.lean) calculan una traslación por diferencias finitas, el prefijo y las cotas de las series. [EffectiveFamily](PolySeam/EffectiveFamily.lean) proporciona una cota común $B$.
2. [EffectiveApprox](PolySeam/EffectiveApprox.lean) decide la igualdad de pesos individuales elevándolos a potencias enteras. La bisección racional da cotas para ambas coordenadas. [EffectiveRadius](PolySeam/EffectiveRadius.lean) busca el menor radio que controla ambos extremos en una familia admisible no vacía.
3. [EffectiveSearch](PolySeam/EffectiveSearch.lean) prueba que todos los competidores suficientemente próximos tienen el multiconjunto de pesos requerido, con una separación uniforme frente a los demás. Las palabras de longitud menor también se controlan. [EffectiveSolver](PolySeam/EffectiveSolver.lean) ensaya $L=1,10,100,\ldots$ y prueba que algún ensayo pasa. Las pruebas de existencia justifican la terminación de la búsqueda sobre predicados decidibles. Cada ensayo realiza operaciones finitas y exactas.
4. [EffectiveGeometry](PolySeam/EffectiveGeometry.lean) y [EffectiveRelative](PolySeam/EffectiveRelative.lean) convierten el certificado en desigualdades entre posiciones enteras. [EffectiveCuts](PolySeam/EffectiveCuts.lean) excluye la cancelación en $J^2+1$ cortes consecutivos mediante el principio del palomar y comparaciones de pares.
5. [EffectiveBounds](PolySeam/EffectiveBounds.lean), [EffectiveScale](PolySeam/EffectiveScale.lean) y [EffectiveTransfer](PolySeam/EffectiveTransfer.lean) controlan denominadores, colas, escala y cambio afín. [EffectiveMeasure](PolySeam/EffectiveMeasure.lean) reúne los umbrales y [Effective](PolySeam/Effective.lean) devuelve el resultado para las concatenaciones originales.

La correspondencia con el apéndice de efectividad del manuscrito se da en la conclusión. La ruta formal emplea una búsqueda racional y comparaciones entre cortes. Las constantes numéricas y el argumento del determinante del texto tienen una derivación distinta.

## Independencia algebraica

La prueba cualitativa [polynomialConcat_independent](PolySeam/Theorem.lean) admite incluso familias infinitas y trabaja sobre los números algebraicos complejos. La estimación cuantitativa de esta versión se enuncia para polinomios de prueba con coeficientes enteros.

## Relación con la Nota XI

[NoteXI.lean](PolySeam/NoteXI.lean) recupera los dos enunciados de la Nota XI de la serie, DOI 10.5281/zenodo.25543169. Reproduce las expresiones de `Seam.concat` y `PowerSeam.digits` en el espacio de nombres `PolySeam.NoteXI` y demuestra la igualdad con la definición general. El proyecto no importa resultados de aquella nota.

| Declaración en PolySeam.NoteXI | Contenido |
| --- | --- |
| `concat_eq` | Coincidencia de las series para el exponente $m+1$ en base diez |
| `integer_powers_independent` | Independencia simultánea de todas las potencias positivas |
| `integer_powers_measure` | Para coeficientes de tamaño a lo sumo $10^H$ con $H\ge0$, la cota es $10^{-K(H+1)}$ |

## Aplicaciones verificadas

Los nombres de la tabla llevan el prefijo `PolySeam.`.

| Declaración | Alcance |
| --- | --- |
| `canonical_algebraic` | Todos los pares $d,m\ge1$ simultáneamente, con coeficiente líder $m/d!$ |
| `CanonicalIndex.signature_surjective` | Todo par realizable ocurre en la familia canónica |
| `integer_powers_independent` | Todas las potencias $n^d$ en una base fija |
| `figurate_independent` | Todos los figurados $\binom{n+d-1}{d}$ |
| `scaled_powers_independent` | Todos los múltiplos $m n^d$ con $m,d\ge1$ en una misma familia |
| `triangular_transcendental` | Trascendencia de $0.13610152128364555\ldots$ en base diez |
| `four_quadratics_decimal` | Independencia conjunta sobre $\overline{\mathbb Q}$ para $n^2,4n^2,10n^2,\binom{n+1}{2}$ |
| `four_quadratics_algebraic` | El mismo cuarteto en una base entera fija arbitraria |

[Examples.lean](PolySeam/Examples.lean) elige $n^d$ cuando $m=d!$ y $m\binom{n+d-1}{d}$ en los demás casos. Así las potencias y los figurados pertenecen a una única familia, con $n$ contado una sola vez. La familia de múltiplos usa otra elección de representantes. [Quadratics.lean](PolySeam/Quadratics.lean) escribe directamente las cuatro sucesiones.

## Ruta de la primera prueba de existencia

1. `Potential`, `PolynomialStream` y `Concatenation` establecen la identidad de costura, su convergencia y el efecto de quitar un prefijo.
2. `Calendar`, `Threshold` y `PolynomialGrowth` obtienen dos términos de la posición del bloque de ancho $dN+k$. En `Phase`, `PolySeam.labels_injective` separa las etiquetas mediante ambos términos.
3. `Rigid`, `Selection`, `Collect` y `Window` aíslan un producto salvo permutación. `Independence` y `Transfer` completan la prueba cualitativa.
4. Para la medida, `Cluster` y `Relative` conservan todos los productos con el mismo peso principal. `GroupCuts` reúne los que difieren por permutación. `Determinant` y `BoundedCuts` excluyen la cancelación simultánea en cortes consecutivos. Al incorporar el logaritmo de los factores positivos en el exponente bastan cotas uniformes superior e inferior.
5. `Force`, `Uniform` y `Scale` comparan las sumas racionales y las colas con la altura. `MeasureTransfer` controla el cambio afín racional y toma el máximo sobre los soportes posibles. `Measure` une estos pasos.

## Verificación reproducible

Desde la raíz descomprimida, con Bash 4 o posterior, Git y Elan instalados, ejecutar

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

La primera ejecución requiere acceso a las dependencias fijadas en `lake-manifest.json` y a la distribución indicada en `lean-toolchain`. La caché de Mathlib se solicita sólo para las importaciones del proyecto. Si ya está instalada, se puede usar `SKIP_CACHE=1 bash verify.sh`. Para compilar solamente, ejecutar `lake build` una vez disponibles las dependencias.

El script inspecciona las fuentes, compila todos los módulos, comprueba los axiomas de cada resultado enumerado en [roots.txt](audit/roots.txt) y reproduce cada módulo local con `leanchecker`. Después envía las declaraciones seleccionadas y sus dependencias desde `leanexport` al verificador independiente Nanoda. La configuración [nanoda.json](nanoda.json) permite exclusivamente `propext`, `Classical.choice` y `Quot.sound`. Los registros de la verificación entregada están en [audit](audit). Cada nueva ejecución escribe sus propios registros en `local-checks`.

Al finalizar, el script ejecuta los ejemplos de Lean y compara las salidas con el registro entregado. La comprobación independiente en Python es opcional. El archivo comprimido incluye las fuentes y los registros. Se excluyen los objetos compilados, la caché de Mathlib y los binarios de Lean.
