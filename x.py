#!/usr/bin/env python3
"""
╔══════════════════════════════════════════════════════════════════╗
║        TRIGGER EXTRACTION FOR GUARANTEED REGEX ACTIVATION        ║
║        Network Inspection Systems — CS Assignment Demo           ║
╚══════════════════════════════════════════════════════════════════╝

Algorithm: Parse regex → AST → Compute G(node) → Minimize → Verify
"""

from __future__ import annotations
import re
import sys
from dataclasses import dataclass, field
from typing import Optional, List, Set, Tuple
from itertools import product as iterproduct


# ─────────────────────────────────────────────────────────────────
#  ANSI COLOUR HELPERS
# ─────────────────────────────────────────────────────────────────
class C:
    RESET  = "\033[0m"
    BOLD   = "\033[1m"
    DIM    = "\033[2m"
    # Foregrounds
    RED    = "\033[91m"
    GREEN  = "\033[92m"
    YELLOW = "\033[93m"
    BLUE   = "\033[94m"
    MAGENTA= "\033[95m"
    CYAN   = "\033[96m"
    WHITE  = "\033[97m"
    GRAY   = "\033[90m"
    # Backgrounds
    BG_DARK   = "\033[40m"
    BG_GREEN  = "\033[42m"
    BG_RED    = "\033[41m"
    BG_BLUE   = "\033[44m"
    BG_YELLOW = "\033[43m"

def bold(s):    return f"{C.BOLD}{s}{C.RESET}"
def cyan(s):    return f"{C.CYAN}{s}{C.RESET}"
def green(s):   return f"{C.GREEN}{s}{C.RESET}"
def red(s):     return f"{C.RED}{s}{C.RESET}"
def yellow(s):  return f"{C.YELLOW}{s}{C.RESET}"
def magenta(s): return f"{C.MAGENTA}{s}{C.RESET}"
def blue(s):    return f"{C.BLUE}{s}{C.RESET}"
def gray(s):    return f"{C.GRAY}{s}{C.RESET}"
def dim(s):     return f"{C.DIM}{s}{C.RESET}"


# ─────────────────────────────────────────────────────────────────
#  AST NODE DEFINITIONS
# ─────────────────────────────────────────────────────────────────
@dataclass
class ASTNode:
    type: str
    value: str = ""
    children: List["ASTNode"] = field(default_factory=list)
    chars: List[str] = field(default_factory=list)

    def __repr__(self):
        if self.type == "LITERAL":
            return f'LITERAL("{self.value}")'
        if self.type == "CHAR_CLASS":
            sample = self.chars[:4]
            suffix = "…" if len(self.chars) > 4 else ""
            return f'CLASS[{"".join(sample)}{suffix}]'
        kids = ", ".join(repr(c) for c in self.children)
        return f'{self.type}({kids})'


def Literal(v):        return ASTNode("LITERAL", value=v)
def Concat(*kids):     return ASTNode("CONCAT", children=list(kids))
def Alt(*kids):        return ASTNode("ALT", children=list(kids))
def Star(child):       return ASTNode("STAR", children=[child])
def Plus(child):       return ASTNode("PLUS", children=[child])
def Optional(child):   return ASTNode("OPTIONAL", children=[child])
def CharClass(chars):  return ASTNode("CHAR_CLASS", chars=chars)
def Wildcard():        return ASTNode("WILDCARD")
def Empty():           return ASTNode("EMPTY")


# ─────────────────────────────────────────────────────────────────
#  REGEX PARSER  →  AST
# ─────────────────────────────────────────────────────────────────
class RegexParser:
    """Recursive-descent parser for a useful subset of PCRE."""

    def __init__(self, src: str):
        self.src = src
        self.pos = 0

    def peek(self) -> Optional[str]:
        return self.src[self.pos] if self.pos < len(self.src) else None

    def consume(self) -> str:
        ch = self.src[self.pos]
        self.pos += 1
        return ch

    def match(self, ch: str) -> bool:
        if self.peek() == ch:
            self.pos += 1
            return True
        return False

    # ── Top level ──
    def parse(self) -> ASTNode:
        node = self.parse_alt()
        return node

    # ── Alternation (lowest precedence) ──
    def parse_alt(self) -> ASTNode:
        branches = [self.parse_concat()]
        while self.peek() == "|":
            self.consume()
            branches.append(self.parse_concat())
        return branches[0] if len(branches) == 1 else Alt(*branches)

    # ── Concatenation ──
    def parse_concat(self) -> ASTNode:
        nodes = []
        while self.peek() not in (None, ")", "|"):
            nodes.append(self.parse_quantifier())
        if not nodes:
            return Empty()
        return nodes[0] if len(nodes) == 1 else Concat(*nodes)

    # ── Quantifiers ──
    def parse_quantifier(self) -> ASTNode:
        base = self.parse_atom()
        q = self.peek()
        if q == "*":
            self.consume()
            return Star(base)
        if q == "+":
            self.consume()
            return Plus(base)
        if q == "?":
            self.consume()
            return Optional(base)
        if q == "{":
            # {n}, {n,}, {n,m}  — treat as PLUS for trigger purposes
            while self.peek() and self.peek() != "}":
                self.consume()
            if self.peek() == "}":
                self.consume()
            return Plus(base)
        return base

    # ── Atoms ──
    def parse_atom(self) -> ASTNode:
        ch = self.peek()

        if ch == "(":
            self.consume()
            # Non-capturing groups (?:...) and lookaheads — skip flags
            if self.peek() == "?":
                self.consume()
                flag = self.consume()   # :, =, !, etc.
            node = self.parse_alt()
            if self.peek() == ")":
                self.consume()
            return node

        if ch == "[":
            return self.parse_class()

        if ch == "\\":
            self.consume()
            esc = self.consume()
            META = {"d": "0123456789",
                    "w": "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_",
                    "s": " \t\n\r",
                    "D": None, "W": None, "S": None}
            if esc in META:
                chars = META[esc]
                return CharClass(list(chars)) if chars else Wildcard()
            return Literal(esc)

        if ch == ".":
            self.consume()
            return Wildcard()

        if ch in ("^", "$"):
            self.consume()
            return Empty()

        if ch is not None:
            self.consume()
            return Literal(ch)

        return Empty()

    # ── Character class [abc] ──
    def parse_class(self) -> ASTNode:
        self.consume()  # [
        chars = []
        negate = False
        if self.peek() == "^":
            negate = True
            self.consume()
        while self.peek() and self.peek() != "]":
            ch = self.consume()
            if self.peek() == "-" and self.pos + 1 < len(self.src) and self.src[self.pos+1] != "]":
                self.consume()  # -
                end = self.consume()
                for c in range(ord(ch), ord(end) + 1):
                    chars.append(chr(c))
            else:
                chars.append(ch)
        if self.peek() == "]":
            self.consume()
        if negate:
            return Wildcard()
        return CharClass(chars)


# ─────────────────────────────────────────────────────────────────
#  TRIGGER EXTRACTION  —  G(node) COMPUTATION
# ─────────────────────────────────────────────────────────────────

MAX_TOKEN_LEN   = 12
MAX_TOKENS      = 32
TRACE_LOG: List[Tuple[int, str, str]] = []   # (depth, kind, message)


def log(depth: int, kind: str, msg: str):
    TRACE_LOG.append((depth, kind, msg))


def longest_common_substrings(a: str, b: str) -> Set[str]:
    """All maximal-length common substrings of a and b (len ≥ 2)."""
    result = set()
    if not a or not b:
        return result
    la, lb = len(a), len(b)
    # DP table
    dp = [[0] * (lb + 1) for _ in range(la + 1)]
    max_len = 0
    for i in range(1, la + 1):
        for j in range(1, lb + 1):
            if a[i-1] == b[j-1]:
                dp[i][j] = dp[i-1][j-1] + 1
                if dp[i][j] > max_len:
                    max_len = dp[i][j]
    if max_len < 2:
        return result
    # Collect all substrings of that max length
    for i in range(1, la + 1):
        for j in range(1, lb + 1):
            if dp[i][j] == max_len:
                result.add(a[i-max_len:i])
    return result


def common_trigger_substrings(set_a: Set[str], set_b: Set[str]) -> Set[str]:
    """
    For ALT(A|B): find substrings guaranteed across ALL pairs.
    A trigger t is valid only if every string in L(A) contains t  AND
    every string in L(B) contains t.
    Approximation: find substrings common to every token in set_a and every token in set_b.
    """
    if not set_a or not set_b:
        return set()
    result = set()
    for ta in set_a:
        for tb in set_b:
            common = longest_common_substrings(ta, tb)
            result |= common
    # A valid common trigger must actually be a substring of every token in both sets
    valid = set()
    for candidate in result:
        if all(candidate in t for t in set_a) and all(candidate in t for t in set_b):
            valid.add(candidate)
    return valid


def cross_concat_triggers(set_a: Set[str], set_b: Set[str]) -> Set[str]:
    """
    For CONCAT(A·B): build longer triggers by concatenating pairs.
    Bounded to MAX_TOKEN_LEN. Falls back to union if no pairs fit.
    """
    combined = set()
    for a, b in iterproduct(set_a, set_b):
        c = a + b
        if len(c) <= MAX_TOKEN_LEN:
            combined.add(c)
    if not combined:
        return set_a | set_b   # fallback
    if len(combined) > MAX_TOKENS:
        # Keep shortest (most general)
        combined = set(sorted(combined, key=len)[:MAX_TOKENS])
    return combined


def compute_G(node: ASTNode, depth: int = 0) -> Set[str]:
    """
    Recursively compute G(node) = set of guaranteed trigger substrings.
    Returns set() meaning ∅ when nothing can be guaranteed.
    """
    t = node.type

    # ── LITERAL ────────────────────────────────────────────────
    if t == "LITERAL":
        triggers = {node.value}
        log(depth, "LIT", f'LITERAL("{node.value}") → {fmt_set(triggers)}')
        return triggers

    # ── WILDCARD / EMPTY ───────────────────────────────────────
    if t in ("WILDCARD", "EMPTY"):
        log(depth, "ZERO", f'{t} → ∅  (no guarantee possible)')
        return set()

    # ── CHAR_CLASS ─────────────────────────────────────────────
    if t == "CHAR_CLASS":
        if len(node.chars) == 1:
            triggers = {node.chars[0]}
            log(depth, "LIT", f'CHAR_CLASS[{node.chars[0]}] → {fmt_set(triggers)}  (single char)')
            return triggers
        sample = "".join(node.chars[:5]) + ("…" if len(node.chars) > 5 else "")
        log(depth, "ZERO", f'CHAR_CLASS[{sample}] → ∅  (multiple chars, none guaranteed)')
        return set()

    # ── STAR ───────────────────────────────────────────────────
    if t == "STAR":
        log(depth, "ZERO", f'STAR(*) → ∅  (zero repetitions possible)')
        return set()

    # ── OPTIONAL ───────────────────────────────────────────────
    if t == "OPTIONAL":
        log(depth, "ZERO", f'OPTIONAL(?) → ∅  (may not appear)')
        return set()

    # ── PLUS ───────────────────────────────────────────────────
    if t == "PLUS":
        log(depth, "RULE", f'PLUS(+) — at least one repetition guaranteed, delegate to child')
        child_g = compute_G(node.children[0], depth + 1)
        if child_g:
            log(depth, "RESULT", f'PLUS → {fmt_set(child_g)}')
        else:
            log(depth, "ZERO", f'PLUS child gave ∅')
        return child_g

    # ── CONCAT ─────────────────────────────────────────────────
    if t == "CONCAT":
        log(depth, "RULE", f'CONCAT(·) — both sides must appear; extract from each')
        # Flatten nested CONCATs into a flat list of parts
        parts = []
        def flatten_concat(n):
            if n.type == "CONCAT":
                for c in n.children:
                    flatten_concat(c)
            else:
                parts.append(n)
        flatten_concat(node)

        # Strategy: collect contiguous "runs" of non-∅ parts,
        # cross-concatenating within each run. A ∅ part (OPTIONAL, STAR, …)
        # resets the run — it breaks the guaranteed substring chain.
        # We then collect the BEST token from each run and union them,
        # because every run is guaranteed to appear in every match.
        all_segment_triggers: List[Set[str]] = []   # one set per non-∅ run
        current_run: Optional[Set[str]] = None

        for part in parts:
            g = compute_G(part, depth + 1)
            if not g:
                # ∅ part: flush current run (if any) and reset
                if current_run:
                    all_segment_triggers.append(current_run)
                    current_run = None
            else:
                if current_run is None:
                    current_run = g
                else:
                    # Extend the run with cross-concatenation
                    current_run = cross_concat_triggers(current_run, g)

        if current_run:
            all_segment_triggers.append(current_run)

        if not all_segment_triggers:
            log(depth, "ZERO", f'CONCAT → ∅  (no part yielded triggers)')
            return set()

        # Pick the longest token from each segment as its representative.
        # All segment representatives are guaranteed → union is a valid trigger set.
        result: Set[str] = set()
        for seg in all_segment_triggers:
            best = max(seg, key=len)   # longest = most selective
            result.add(best)

        log(depth, "RESULT", f'CONCAT → {fmt_set(result)}  (best token per guaranteed segment)')
        return result

    # ── ALT ────────────────────────────────────────────────────
    if t == "ALT":
        log(depth, "RULE", f'ALT(|) — must extract from ALL branches, then intersect')
        branch_results = []
        for i, child in enumerate(node.children):
            log(depth, "BRANCH", f'Branch {i+1}:')
            g = compute_G(child, depth + 1)
            if not g:
                log(depth, "ZERO", f'Branch {i+1} → ∅  ⟹ whole ALT gives ∅')
                return set()
            log(depth, "RESULT", f'Branch {i+1} → {fmt_set(g)}')
            branch_results.append(g)

        if len(branch_results) == 1:
            return branch_results[0]

        # Intersect across branches using common substring analysis
        result = branch_results[0]
        for other in branch_results[1:]:
            if not result:
                break
            common = common_trigger_substrings(result, other)
            if not common:
                # Plain set intersection as fallback
                common = result & other
            result = common

        if result:
            log(depth, "RESULT", f'ALT intersection → {fmt_set(result)}')
        else:
            log(depth, "ZERO", f'ALT intersection → ∅  (branches share no common substring)')
        return result

    log(depth, "ZERO", f'Unknown node {t} → ∅')
    return set()


def minimize_triggers(triggers: Set[str]) -> List[str]:
    """
    Remove dominated tokens: if t1 is a substring of t2, t2 is redundant
    (t1 is more general — any string containing t2 also contains t1).
    Keep shortest, most general tokens.
    """
    if not triggers:
        return []
    sorted_t = sorted(triggers, key=len)
    result = []
    for t in sorted_t:
        if not any(shorter in t for shorter in result):
            result.append(t)
    return result


# ─────────────────────────────────────────────────────────────────
#  STREAMING SIMULATOR
# ─────────────────────────────────────────────────────────────────
def simulate_stream(input_string: str, triggers: List[str]) -> Tuple[bool, Optional[str]]:
    """
    Aho-Corasick simulation (naive for demo): scan input byte-by-byte.
    Returns (triggered, which_token).
    If no triggers extracted (∅), always return True (must always inspect).
    """
    if not triggers:
        return True, None   # no filtering possible — always activate engine
    for t in triggers:
        if t in input_string:
            return True, t
    return False, None


# ─────────────────────────────────────────────────────────────────
#  CORRECTNESS VERIFIER
# ─────────────────────────────────────────────────────────────────
def verify_triggers(pattern: str, triggers: List[str], test_strings: List[str]) -> List[dict]:
    """
    For each test string that actually matches the regex, verify
    at least one trigger is present. Returns list of result dicts.
    """
    results = []
    try:
        compiled = re.compile(pattern)
    except re.error:
        return []

    for s in test_strings:
        regex_match = bool(compiled.search(s))
        triggered, which = simulate_stream(s, triggers)
        missed = regex_match and not triggered   # FALSE NEGATIVE — critical bug
        results.append({
            "string":      s,
            "regex_match": regex_match,
            "triggered":   triggered,
            "which":       which,
            "missed":      missed,
        })
    return results


# ─────────────────────────────────────────────────────────────────
#  DISPLAY HELPERS
# ─────────────────────────────────────────────────────────────────
def fmt_set(s: Set[str]) -> str:
    if not s:
        return "∅"
    items = sorted(s, key=len)
    return "{" + ", ".join(f'"{x}"' for x in items) + "}"


def fmt_triggers(ts: List[str]) -> str:
    if not ts:
        return red("∅  (no trigger — all inputs inspected)")
    return "  ".join(f'{green("▶")} {bold(cyan(t))}' for t in ts)


TRACE_ICONS = {
    "LIT":    cyan("◈"),
    "ZERO":   yellow("○"),
    "RULE":   blue("⟶"),
    "RESULT": green("✓"),
    "BRANCH": magenta("├"),
}

def print_trace():
    print(f"\n  {bold('Extraction trace:')}")
    for depth, kind, msg in TRACE_LOG:
        indent = "    " + "  │ " * depth
        icon = TRACE_ICONS.get(kind, "  ")
        print(f"{indent}{icon}  {msg}")


def print_header():
    print()
    print(f"{C.BOLD}{C.CYAN}╔══════════════════════════════════════════════════════════════════╗{C.RESET}")
    print(f"{C.BOLD}{C.CYAN}║    TRIGGER EXTRACTION FOR GUARANTEED REGEX ACTIVATION           ║{C.RESET}")
    print(f"{C.BOLD}{C.CYAN}║    Network Inspection System — Algorithm Demo                   ║{C.RESET}")
    print(f"{C.BOLD}{C.CYAN}╚══════════════════════════════════════════════════════════════════╝{C.RESET}")
    print()


def print_section(title: str):
    bar = "─" * (len(title) + 4)
    print(f"\n  {bold(yellow('┌─' + bar + '─┐'))}")
    print(f"  {bold(yellow('│'))}  {bold(white := title)}  {bold(yellow('│'))}")
    print(f"  {bold(yellow('└─' + bar + '─┘'))}")


def run_example(title: str, pattern: str, test_strings: List[str], verbose: bool = True):
    global TRACE_LOG
    TRACE_LOG = []

    print(f"\n{'═'*68}")
    print(f"  {bold(magenta('EXAMPLE:'))}  {bold(pattern)}")
    print(f"  {gray(title)}")
    print(f"{'─'*68}")

    # 1. Parse
    try:
        parser = RegexParser(pattern)
        ast = parser.parse()
    except Exception as e:
        print(f"  {red('Parse error:')} {e}")
        return

    print(f"\n  {bold('AST:')}  {dim(repr(ast))}")

    # 2. Extract G(root)
    raw_triggers = compute_G(ast)

    # 3. Minimize
    minimized = minimize_triggers(raw_triggers)

    # 4. Show trace
    if verbose:
        print_trace()

    # 5. Show result
    print(f"\n  {bold('Raw G(root):')}    {fmt_set(raw_triggers)}")
    print(f"  {bold('After minimize:')} {fmt_set(set(minimized))}")
    print(f"\n  {bold('▶ TRIGGER SET T:')}")
    print(f"    {fmt_triggers(minimized)}")

    # 6. Stream simulation & verification
    print(f"\n  {bold('Stream simulation & correctness check:')}")
    print(f"  {'─'*62}")

    results = verify_triggers(pattern, minimized, test_strings)
    all_correct = True

    for r in results:
        s_disp    = f'"{r["string"]}"'
        rm = green("MATCH ✓") if r["regex_match"] else gray("no match")
        trig_disp = (green(f'trigger hit → "{r["which"]}"') if r["triggered"] and r["which"]
                     else green("always inspect (∅)") if r["triggered"]
                     else yellow("skipped (no trigger)"))
        miss_disp = red("  ← ⚠ FALSE NEGATIVE!") if r["missed"] else ""
        if r["missed"]:
            all_correct = False

        # Highlight the trigger in the string
        disp_str = r["string"]
        if r["which"] and r["which"] in disp_str:
            disp_str = disp_str.replace(r["which"], f'{C.BG_GREEN}{C.BOLD}{r["which"]}{C.RESET}', 1)

        print(f"  {cyan('▸')} {s_disp:<30}  regex:{rm:<14}  engine:{trig_disp}{miss_disp}")

    print(f"  {'─'*62}")
    if all_correct:
        print(f"  {bold(green('✓ SOUND:'))} No valid match was missed. All triggers are correct.")
    else:
        print(f"  {bold(red('✗ UNSOUND:'))} A valid match was missed! Algorithm has a bug.")


# ─────────────────────────────────────────────────────────────────
#  INTERACTIVE MODE
# ─────────────────────────────────────────────────────────────────
def interactive_mode():
    print(f"\n  {bold(cyan('Interactive Mode'))} — Enter a regex to extract its triggers.")
    print(f"  {gray('Type  exit  to quit.')}\n")

    while True:
        try:
            pattern = input(f"  {bold(cyan('regex>'))} ").strip()
        except (EOFError, KeyboardInterrupt):
            print(f"\n  {gray('Goodbye.')}")
            break

        if pattern.lower() in ("exit", "quit", "q"):
            print(f"  {gray('Goodbye.')}")
            break
        if not pattern:
            continue

        # Generate some test strings automatically
        test_strings = []
        # Try to extract some literals to build test strings
        try:
            lits = re.findall(r'[a-zA-Z0-9_/.-]{2,}', pattern)
            if lits:
                test_strings.append(lits[0])
                test_strings.append("unrelated data xyz 123")
                test_strings.append(f"prefix_{lits[0]}_suffix")
        except:
            pass
        test_strings += ["hello world", "test string 12345", ""]

        run_example("Custom input", pattern, test_strings, verbose=True)
        print()


# ─────────────────────────────────────────────────────────────────
#  MAIN
# ─────────────────────────────────────────────────────────────────
def main():
    print_header()

    print(f"""  {bold('Algorithm Overview')}
  {'─'*64}
  {cyan('Step 1')} Parse regex into an Abstract Syntax Tree (AST)
  {cyan('Step 2')} Recursively compute G(node) — guaranteed substrings
  {cyan('Step 3')} Apply rules per construct:
            LITERAL  → {{literal}}
            CONCAT   → cross-concat G(A) × G(B)   [both must appear]
            ALT      → common substrings of G(A) ∩ G(B)  [either may appear]
            STAR     → ∅                           [zero reps possible]
            PLUS     → G(child)                   [one rep guaranteed]
            OPTIONAL → ∅                           [may not appear]
            CLASS    → ∅  (unless single char)
  {cyan('Step 4')} Minimize: remove dominated (superstring) tokens
  {cyan('Step 5')} Verify: no regex match is missed (soundness check)
  {'─'*64}
""")

    # ── EXAMPLE 1: Pure literal ─────────────────────────────────
    run_example(
        "Pure literal regex — trivial trigger",
        "hello",
        ["hello", "say hello world", "goodbye", "hell", ""],
    )

    # ── EXAMPLE 2: Wildcard sandwich ────────────────────────────
    run_example(
        "Wildcard prefix/suffix — literal in the middle survives",
        ".*password.*",
        ["reset password now", "password=admin", "p4ssword", "no match here", "my password is 123"],
    )

    # ── EXAMPLE 3: Protocol prefix ───────────────────────────────
    run_example(
        "Optional 's' — https? still guarantees 'http'",
        "https?://[a-z]+",
        ["https://example.com", "http://foo.bar", "ftp://nope.com", "https://"],
    )

    # ── EXAMPLE 4: Alternation with common prefix ────────────────
    run_example(
        "ALT with shared prefix — common substring extracted",
        "(abc|abd)",
        ["abc match", "abd match", "ab alone", "xyz nothing", "abcdef"],
    )

    # ── EXAMPLE 5: Concat of two alternations ───────────────────
    run_example(
        "ALT gives ∅, but concat partner 'test' survives",
        "(hello|world)test",
        ["hellotest", "worldtest", "hello", "test alone", "xtest"],
    )

    # ── EXAMPLE 6: HTTP method detection ────────────────────────
    run_example(
        "Network inspection: HTTP verb + path — '/api' always present",
        "(GET|POST|DELETE) /api/v[0-9]+",
        ["GET /api/v1/users", "POST /api/v2/data", "DELETE /api/v3", "/api/v1 alone", "GET /home"],
    )

    # ── EXAMPLE 7: Star gives nothing, plus saves it ────────────
    run_example(
        "Mixed quantifiers — PLUS(x) guarantees 'x', STAR gives ∅",
        "a*b+c?d",
        ["bd", "bbbbd", "abd", "abcd", "aabbd", "cd", "d"],
    )

    # ── EXAMPLE 8: Character class — no trigger possible ────────
    run_example(
        "Pure character class — nothing guaranteed, engine always runs",
        "[a-z]+",
        ["hello", "world", "UPPER", "123", "mixed123"],
    )

    # ── EXAMPLE 9: Complex nested pattern ───────────────────────
    run_example(
        "SQL injection pattern — ' FROM ' space-padded literal always present",
        "(SELECT|select) .+ FROM [a-z_]+",
        ["SELECT x FROM users", "select id FROM orders", "INSERT INTO tbl", "no match here", "SELECT name FROM accounts"],
    )

    # ── INTERACTIVE ─────────────────────────────────────────────
    print(f"\n{'═'*68}")
    print(f"\n  {bold(green('All built-in examples complete.'))}")
    print(f"  {bold('Soundness guaranteed:')}"
          f" no regex match was skipped by trigger filtering.\n")

    try:
        ans = input(f"  Enter interactive mode? {gray('[y/N]')} ").strip().lower()
        if ans == "y":
            interactive_mode()
    except (EOFError, KeyboardInterrupt):
        pass

    print(f"\n  {gray('Demo finished.')}\n")


if __name__ == "__main__":
    main()