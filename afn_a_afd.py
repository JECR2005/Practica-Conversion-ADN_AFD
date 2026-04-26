"""
==============================================================
  Programa : Conversión de AFN a AFD
  Materia  : Lenguajes y Autómatas
  Teoría   : Construcción de subconjuntos (Subset Construction)
==============================================================

Definiciones implementadas:
  - AFN  M  = (Q,  Σ, q0,  F,  δ)
  - AFD  M' = (Q', Σ, q'0, F', δ')

Método:
  Paso 1 → q'0 = [q0]
  Paso 2 → δ'([q0,…,qn], a) = δ(q0,a) ∪ δ(q1,a) ∪ … ∪ δ(qn,a)
            Se repite para cada nuevo estado encontrado hasta que no
            aparezcan más estados nuevos.
  Paso 3 → Q' = conjunto de todos los estados alcanzados
            F' = {ri | ri incluye algún estado de F}
"""

import sys
import random
from collections import OrderedDict

# ── Forzar UTF-8 en la consola de Windows ───────────────────
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")


# ─────────────────────────────────────────────────────────────
#  Clase AFN  (reutilizada / compatible con la práctica previa)
# ─────────────────────────────────────────────────────────────
class AFN:
    """
    Autómata Finito No Determinista.

    Parámetros
    ----------
    estados  : set  – Q
    alfabeto : set  – Σ
    q0       : str  – estado inicial
    finales  : set  – F
    delta    : dict – δ: (estado, símbolo) → set(estados)
    """

    def __init__(self, estados: set, alfabeto: set, q0: str,
                 finales: set, delta: dict):
        self.Q  = estados
        self.S  = alfabeto
        self.q0 = q0
        self.F  = finales
        # Normalizar a frozenset para facilitar operaciones de conjuntos
        self.d  = {k: frozenset(v) for k, v in delta.items()}

    def transicion(self, estado: str, simbolo: str) -> frozenset:
        """δ(q, a) → conjunto de estados destino (vacío si no está definida)."""
        return self.d.get((estado, simbolo), frozenset())


# ─────────────────────────────────────────────────────────────
#  Clase AFD  (resultado de la conversión)
# ─────────────────────────────────────────────────────────────
class AFD:
    """
    Autómata Finito Determinista.

    Parámetros
    ----------
    estados  : list  – Q' como lista ordenada de nombres (r0, r1, …)
    alfabeto : set   – Σ (mismo que el AFN)
    q0       : str   – estado inicial (r0)
    finales  : set   – F'
    delta    : dict  – δ': (estado, símbolo) → estado
    mapa     : dict  – frozenset → nombre ri  (para mostrar equivalencias)
    """

    def __init__(self, estados, alfabeto, q0, finales, delta, mapa):
        self.Q    = estados
        self.S    = alfabeto
        self.q0   = q0
        self.F    = finales
        self.d    = delta
        self.mapa = mapa   # frozenset(qi, …) → "ri"


# ─────────────────────────────────────────────────────────────
#  Algoritmo de conversión  (Construcción de Subconjuntos)
# ─────────────────────────────────────────────────────────────
def convertir(afn: AFN, verbose: bool = True) -> AFD:
    """
    Construye el AFD equivalente M' a partir del AFN M
    usando el método de construcción de subconjuntos.

    Retorna un objeto AFD con todos sus componentes calculados.
    """
    simbolos = sorted(afn.S)

    if verbose:
        print("\n" + "═" * 62)
        print("  CONVERSIÓN  AFN  →  AFD")
        print("  Método: Construcción de Subconjuntos")
        print("═" * 62)
        print(f"\n  Paso 1 → q'₀ = [q0] = [{afn.q0}]")
        print("\n  Paso 2 → Calcular δ'")
        print("  " + "─" * 58)

    # ── Paso 1: estado inicial del AFD ───────────────────────
    q0_afd = frozenset({afn.q0})      # [q0] como frozenset

    # Estructuras de trabajo
    visitados   = OrderedDict()       # frozenset → nombre "ri"
    por_visitar = [q0_afd]            # cola de estados nuevos
    delta_afd   = {}                  # (nombre_ri, simbolo) → nombre_rj
    contador    = 0

    def nombre(fs: frozenset) -> str:
        """Devuelve el nombre ri ya asignado o lo crea."""
        nonlocal contador
        if fs not in visitados:
            visitados[fs] = f"r{contador}"
            contador += 1
        return visitados[fs]

    nombre(q0_afd)   # Registrar r0 = [q0]

    # ── Paso 2: calcular δ' ──────────────────────────────────
    while por_visitar:
        estado_actual = por_visitar.pop(0)
        nombre_actual = nombre(estado_actual)
        estados_str   = "[" + ", ".join(sorted(estado_actual)) + "]"

        if verbose:
            print(f"\n  Estado {nombre_actual} = {estados_str}")

        for simbolo in simbolos:
            # δ'([q0,…,qn], a) = ⋃ δ(qi, a)
            union = frozenset(
                q2
                for q1 in estado_actual
                for q2 in afn.transicion(q1, simbolo)
            )

            union_str = "[" + ", ".join(sorted(union)) + "]" if union else "∅"

            # Calcular la unión paso a paso para mostrar en verbose
            if verbose:
                partes = []
                for q1 in sorted(estado_actual):
                    dest = afn.transicion(q1, simbolo)
                    celda = "{" + ", ".join(sorted(dest)) + "}" if dest else "∅"
                    partes.append(f"δ({q1},{simbolo})={celda}")
                detalle = "  ∪  ".join(partes)
                print(f"    δ'({estados_str}, {simbolo}) = {detalle} = {union_str}")

            # Si es un nuevo estado, agregarlo a la cola
            if union not in visitados:
                visitados[union] = f"r{contador}"
                contador += 1
                por_visitar.append(union)

            delta_afd[(nombre_actual, simbolo)] = nombre(union)

    # ── Paso 3: determinar Q' y F' ───────────────────────────
    estados_afd = list(visitados.values())
    q0_nombre   = visitados[q0_afd]

    # F' = { ri | ri incluye algún estado final de F }
    finales_afd = set()
    for fs, ri in visitados.items():
        if fs & afn.F:          # intersección no vacía con F
            finales_afd.add(ri)

    if verbose:
        print("\n  " + "─" * 58)
        print("\n  Paso 3 → Renombrar estados y determinar Q' y F'\n")
        col = 22
        print(f"  {'Nombre':<8}  {'Subconjunto':<{col}}  {'¿Final?'}")
        print("  " + "─" * (8 + 2 + col + 2 + 8))
        for fs, ri in visitados.items():
            sub   = "[" + ", ".join(sorted(fs)) + "]" if fs else "∅"
            final = "✔ F'" if ri in finales_afd else ""
            print(f"  {ri:<8}  {sub:<{col}}  {final}")

    return AFD(
        estados  = estados_afd,
        alfabeto = afn.S,
        q0       = q0_nombre,
        finales  = finales_afd,
        delta    = delta_afd,
        mapa     = {v: k for k, v in visitados.items()},  # ri → frozenset
    )


# ─────────────────────────────────────────────────────────────
#  Mostrar tabla de transición del AFN original
# ─────────────────────────────────────────────────────────────
def mostrar_tabla_afn(afn: AFN):
    """Imprime la tabla δ del AFN."""
    simbolos = sorted(afn.S)
    estados  = sorted(afn.Q)
    col_w    = 16

    print(f"\n{'─'*62}")
    print("  TABLA DE TRANSICIÓN δ  —  AFN")
    print(f"{'─'*62}")
    header = f"  {'δ':<12}" + "".join(f"{s:^{col_w}}" for s in simbolos)
    print(header)
    print("  " + "─" * (12 + col_w * len(simbolos)))

    for q in estados:
        marca = " ←F" if q in afn.F else ("←q0" if q == afn.q0 else "   ")
        fila  = f"  {q:<6}{marca:<6}"
        for s in simbolos:
            dest  = afn.d.get((q, s), frozenset())
            celda = "{" + ", ".join(sorted(dest)) + "}" if dest else "∅"
            fila += f"{celda:^{col_w}}"
        print(fila)
    print(f"{'─'*62}")


# ─────────────────────────────────────────────────────────────
#  Mostrar tabla de transición del AFD resultante
# ─────────────────────────────────────────────────────────────
def mostrar_tabla_afd(afd: AFD):
    """Imprime la tabla δ' del AFD construido."""
    simbolos = sorted(afd.S)
    col_w    = 10

    sep = "─" * 62
    titulo_delta = "δ'"
    print(f"\n{sep}")
    print("  TABLA DE TRANSICIÓN δ'  —  AFD RESULTANTE")
    print(sep)
    header = f"  {titulo_delta:<12}" + "".join(f"{s:^{col_w}}" for s in simbolos)
    print(header)
    print("  " + "─" * (12 + col_w * len(simbolos)))

    for ri in afd.Q:
        marca = " ←F'" if ri in afd.F else ("←q'0" if ri == afd.q0 else "    ")
        fila  = f"  {ri:<6}{marca:<6}"
        for s in simbolos:
            dest  = afd.d.get((ri, s), "∅")
            fila += f"{dest:^{col_w}}"
        print(fila)
    print(f"{'─'*62}")


# ─────────────────────────────────────────────────────────────
#  Mostrar resumen de M'
# ─────────────────────────────────────────────────────────────
def mostrar_resumen_afd(afd: AFD):
    """Imprime los componentes formales de M'."""
    print(f"\n{'═'*62}")
    print("  RESULTADO  —  AFD  M'")
    print(f"{'═'*62}")
    print(f"  Q'  = {{ {', '.join(afd.Q)} }}")
    print(f"  Σ   = {{ {', '.join(sorted(afd.S))} }}")
    print(f"  q'₀ = {afd.q0}")
    print(f"  F'  = {{ {', '.join(sorted(afd.F))} }}")
    mostrar_tabla_afd(afd)


# ─────────────────────────────────────────────────────────────
#  Generación aleatoria del AFN
# ─────────────────────────────────────────────────────────────
def generar_afn_aleatorio() -> AFN:
    """
    Solicita al usuario los parámetros del AFN (Q, Σ, q0, F)
    y genera aleatoriamente la función de transición δ.

    Para cada par (estado, símbolo) elige un subconjunto aleatorio
    de estados destino (puede ser vacío ∅).
    """
    print("\n  Ingrese los parámetros del AFN:")
    estados  = set(input("  Estados Q (ej: q0,q1,q2,q3): ").replace(" ", "").split(","))
    alfabeto = set(input("  Alfabeto Σ (ej: 0,1): ").replace(" ", "").split(","))
    q0       = input("  Estado inicial q0: ").strip()
    finales  = set(input("  Estados finales F (ej: q2,q3): ").replace(" ", "").split(","))

    lista_estados = sorted(estados)

    # ── Generar δ aleatoriamente ─────────────────────────────
    # Para cada (q, a) se elige al azar un subconjunto no vacío
    # con probabilidad 0.70, o ∅ con probabilidad 0.30.
    delta = {}
    for q in lista_estados:
        for s in sorted(alfabeto):
            if random.random() < 0.70:          # 70 % → hay transición
                k = random.randint(1, max(1, len(lista_estados) // 2 + 1))
                destinos = set(random.sample(lista_estados, min(k, len(lista_estados))))
            else:                               # 30 % → transición vacía
                destinos = set()
            delta[(q, s)] = destinos

    return AFN(estados, alfabeto, q0, finales, delta)


# ─────────────────────────────────────────────────────────────
#  Punto de entrada
# ─────────────────────────────────────────────────────────────
def main():
    print("\n" + "═" * 62)
    print("   CONVERSOR  AFN  →  AFD")
    print("   Lenguajes y Autómatas  —  Construcción de Subconjuntos")
    print("═" * 62)

    while True:
        print("\n  Opciones:")
        print("  [1] Generar un AFN aleatorio")
        print("  [0] Salir")
        print("─" * 62)
        opcion = input("  Selección: ").strip()

        if opcion == "1":
            afn = generar_afn_aleatorio()

        elif opcion == "0":
            print("\n  Programa terminado. ¡Hasta luego!\n")
            break

        else:
            print("  ⚠️  Opción no válida.")
            continue

        # Mostrar el AFN generado
        mostrar_tabla_afn(afn)

        # ── Ejecutar la conversión ───────────────────────────
        input("\n  Presione Enter para iniciar la conversión…")
        afd = convertir(afn, verbose=True)

        # ── Mostrar resultado ────────────────────────────────
        mostrar_resumen_afd(afd)

        print(f"\n{'═'*62}\n")


if __name__ == "__main__":
    main()
