module

public import Paper3RiffordArrival.Cover
public meta import Lean.Elab.Term

/-!
# Certificates as text

The term `cover_tree% "…"` stands for the certificate that the string describes. The elaborator only writes
down constructors of `Cover.Tree`. It is not trusted: the kernel sees the resulting term, and `Cover.check`
verifies it.

The string is the tree in prefix notation. A letter for the constructor is followed by its arguments:

* `L[ms]` is `leaf`, `C(f) T T'` is `cut`, `P w (P)[mL][mR] T` is `point`,
* `T lo [ms] T T'` is `train`, `N T T'` is `next`, and `D` is `done`.

Multipliers are in brackets and coefficients of forms in parentheses. In a list `zn` stands for `n` zeros.
Spaces and line breaks separate numbers and have no other meaning.
-/

public meta section

namespace Paper3.Cover.Text

open Lean Elab

/-- A token: a letter or bracket, a number, or a run of zeros. -/
inductive Token
  | char (c : Char)
  | num (n : ℤ)
  | zeros (n : ℕ)

/-- The token that ends when a number has been read. The character is `-`, `z` or `+`. -/
def flush : Option (Char × ℕ) → Array Token → Array Token
  | none, out => out
  | some ('-', n), out => out.push (.num (-n))
  | some ('z', n), out => out.push (.zeros n)
  | some (_, n), out => out.push (.num n)

/-- Split a string into tokens. -/
def tokens (s : String) : List Token :=
  let r := s.foldl (init := ((#[], none) : Array Token × Option (Char × ℕ))) fun (out, cur) c =>
    if c.isDigit then
      let d := c.toNat - '0'.toNat
      (out, some (match cur with | none => ('+', d) | some (k, n) => (k, 10 * n + d)))
    else if c = '-' ∨ c = 'z' then (flush cur out, some (c, 0))
    else if c.isWhitespace then (flush cur out, none)
    else ((flush cur out).push (.char c), none)
  (flush r.2 r.1).toList

/-- A parser reads from a list of tokens. -/
abbrev Parser := StateT (List Token) (Except String)

/-- The next token. -/
def next : Parser Token := fun
  | t :: ts => .ok (t, ts)
  | [] => .error "unexpected end of the certificate"

/-- A number. -/
def number : Parser ℤ := do
  let .num n ← next | throw "number expected"
  return n

/-- The numbers up to the next bracket. -/
def items : List Token → List ℤ × List Token
  | .num n :: ts => (items ts).map (n :: ·) id
  | .zeros n :: ts => (items ts).map (List.replicate n 0 ++ ·) id
  | .char _ :: ts => ([], ts)
  | [] => ([], [])

/-- A list of numbers after the opening bracket `c`. -/
def numbers (c : Char) : Parser (List ℤ) := do
  let .char d ← next | throw s!"{c} expected"
  unless d = c do throw s!"{c} expected"
  return ← modifyGet items

/-- A list as an expression. -/
def mkList (α : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [0]) α) (mkApp (mkConst ``List.nil [0]) α)

/-- An integer as an expression. -/
def mkInt : ℤ → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- A linear form. -/
def form : Parser Expr := return mkList (mkConst ``Int) ((← numbers '(').map mkInt)

/-- A list of multipliers. -/
def multipliers : Parser Expr :=
  return mkList (mkConst ``Nat) ((← numbers '[').map fun n => mkRawNatLit n.toNat)

/-- A certificate of bounded depth. -/
def tree : ℕ → Parser Expr
  | 0 => throw "the certificate is too deep"
  | d + 1 => do
    let .char c ← next | throw "letter expected"
    match c with
    | 'L' => return mkApp (mkConst ``Tree.leaf) (← multipliers)
    | 'C' => return mkApp3 (mkConst ``Tree.cut) (← form) (← tree d) (← tree d)
    | 'P' =>
      let w := mkRawNatLit (← number).toNat
      return mkApp5 (mkConst ``Tree.point) w (← form) (← multipliers) (← multipliers) (← tree d)
    | 'T' =>
      let lo := mkInt (← number)
      return mkApp4 (mkConst ``Tree.train) lo (← multipliers) (← tree d) (← tree d)
    | 'N' => return mkAppB (mkConst ``Tree.next) (← tree d) (← tree d)
    | 'D' => return mkConst ``Tree.done
    | _ => throw s!"unknown letter {c}"

/-- The certificate described by the string. -/
elab "cover_tree% " s:str : term => do
  match (tree 1000).run (tokens s.getString) with
  | .ok (e, []) => return e
  | .ok _ => throwError "unexpected text after the certificate"
  | .error msg => throwError msg

end Paper3.Cover.Text
