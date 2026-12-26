# El método de costuras · Notas I–XII

[![Verificación de Lean](https://github.com/AlfonsoLarsen/Lean-Check/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/AlfonsoLarsen/Lean-Check/actions/workflows/verify.yml)

**Alfonso Diego Larsen** · [Índice de las demostraciones](README.md#proof-index) · [Procedencia y DOI](SOURCES.md)

Cada nota tiene su propio proyecto de Lean 4, con las versiones de Lean y Mathlib fijadas. Podés descargar el ZIP de GitHub y descomprimirlo o clonar el repositorio con Git.

## Nota XII · Independencia algebraica conjunta de concatenaciones polinómicas en una base fija

**Zenodo** · Versión 1 [10.5281/zenodo.25645728](https://doi.org/10.5281/zenodo.25645728) · Todas las versiones [10.5281/zenodo.25645727](https://doi.org/10.5281/zenodo.25645727)

[Artículo en inglés](papers/12/Joint_Concatenations_B.pdf) · [Proyecto Lean](notes/12/) · [Descargar Lean](papers/12/PolySeam_Effective.zip?raw=true) · [Suplemento completo](papers/12/Joint_Concatenations_B.zip?raw=true)

Lean 4 verifica la [independencia algebraica conjunta](notes/12/PolySeam/Theorem.lean#L50) y un [algoritmo que calcula un exponente admisible](notes/12/PolySeam/Effective.lean#L36). La mejora a $K=31$ para cuadrados y triangulares en base diez, hasta grado dos, se demuestra en el artículo con certificados enteros. Para verificar la formalización y el ejemplo calculado ejecutá `bash verify.sh 12` desde la raíz del repositorio.

## Verificar una nota

Usá Linux o Ubuntu en WSL con [Elan](https://github.com/leanprover/elan), Git, Bash, Python 3.10 o posterior, GNU coreutils, grep y diff. Abrí una terminal en la carpeta donde está este archivo.

```bash
python3 integrity.py
bash verify.sh 01
```

El primer comando comprueba los archivos sin conexión. El segundo descarga las dependencias necesarias y verifica la nota I. Si termina con `PASS: Note 01` y código de salida cero, se completaron los controles de esa nota. Para las filas de Fibonacci de razón racional general ejecutá `bash verify.sh 10`. Para la independencia algebraica de las constantes de concatenación de todas las potencias enteras ejecutá `bash verify.sh 11`. Para la serie completa ejecutá `bash verify.sh all`. La ejecución se detiene ante el primer error.

Cada proyecto conserva sus dependencias en su propia carpeta `.lake`. Si tenés poco espacio, empezá por una sola nota. Para reducir el uso simultáneo de memoria podés ejecutar `LEAN_NUM_THREADS=1 bash verify.sh 10`.

## Qué revisar

Leé las hipótesis de la declaración enlazada en el índice y las dependencias que comunica `#print axioms`. Cada proyecto conserva sus propios controles. Algunos incluyen una segunda verificación con `leanchecker`. Los ejemplos numéricos son auxiliares. Los registros incluidos sirven para comparar con tu ejecución.

Las investigaciones en papel sobre la constante de Euler quedan fuera del repositorio. Al armar esta colección se verificó la integridad de las fuentes. No se ejecutó una recompilación conjunta desde cero.
