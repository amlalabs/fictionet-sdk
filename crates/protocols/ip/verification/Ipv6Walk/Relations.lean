import Ipv6Walk.Options
import Ipv6Walk.Chain
import Ipv6Walk.Constants

/-! # What a step of the IPv6 walk is related to: the spec's walk from the same position -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

open Ipv6WalkInternal

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

/-! ## One step of the walk over the headers -/

/-- The spec's walk from the header `nh` at `pos`, named by the field at
`nhPos`, over the payload's octets from `pos`. -/
def WC (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nh nhPos : Nat) (first : Bool) (pos : Nat) : ChainWalk :=
  walkChain cfg bd.payload.val nh nhPos first pos (seg (wire p.val) pos bd.end.val) bd.base.val

/-- The spec's option-limit walk from the header `nh` at `pos` over the payload's
octets from `pos`. -/
def WL (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nh nhPos : Nat) (first : Bool) (pos : Nat) : Option Nat :=
  walkChainOptionLimit cfg 8 bd.payload.val nh nhPos first pos (seg (wire p.val) pos bd.end.val) bd.base.val


/-- The walk breaks the rule behind `e`. -/
def Refuses (cw : ChainWalk) (e : Ipv6Error) : Prop :=
  (e ∈ cw.soft ∨ ∃ es, cw.result = .error es ∧ e ∈ es) ∧ e ≠ .truncated ∧ e ≠ .badVersion



theorem refuses_one (cw : ChainWalk) (e : Ipv6Error) (hn : e ≠ .truncated ∧ e ≠ .badVersion)
    (h : cw.result = .error [e]) : Refuses cw e :=
  ⟨Or.inr ⟨[e], h, by simp⟩, hn⟩

/-- The options walk never stops for a reason outside the headers. -/
theorem wo_ne (hbh : Bool) (hs base : Nat) : ∀ n (pos : Nat) (l : Bytes), l.length ≤ n →
    (walkOptions cfg hbh hs base pos l).stop ≠ some .truncated ∧
      (walkOptions cfg hbh hs base pos l).stop ≠ some .badVersion := by
  intro n
  induction n with
  | zero =>
    intro pos l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [walkOptions_nil]
  | succ n ih =>
    intro pos l hl
    match l with
    | [] => simp [walkOptions_nil]
    | t :: rest =>
      by_cases h0 : t.toNat = 0
      · rw [walkOptions_pad1 _ _ _ _ _ _ h0]; exact ih _ _ (by simp at hl; omega)
      match rest with
      | [] => rw [walkOptions_short _ _ _ _ _ h0]; simp
      | len :: data =>
        by_cases hl2 : data.length < len.toNat
        · rw [walkOptions_long _ _ _ _ _ _ _ h0 hl2]; simp
        rw [walkOptions_tlv _ _ _ _ _ _ _ h0 (by omega)]
        split
        · rename_i e heq
          unfold optStop at heq
          constructor <;> intro h <;> simp only [Option.some.injEq] at h <;> subst h <;>
            split_ifs at heq <;> simp at heq
        · exact ih _ _ (by simp at hl ⊢; omega)

theorem slice_seg2 (b : Bytes) (a e size : Nat) (h : a + size ≤ e) (h2 : 2 ≤ size) :
    slice (seg b a e) 2 (size - 2) = seg b (a + 2) (a + size) := by
  unfold slice
  rw [seg_drop, seg_take _ _ _ _ (by omega)]
  congr 1; omega

theorem byteAt_segk (b : Bytes) (a e k : Nat) (h : a + k < e) :
    byteAt (seg b a e) k = byteAt b (a + k) := by
  rw [byteAt_seg _ _ _ _]; simp [h]


namespace Ipv6WalkInternal

/-- The spec's tail for a Rust tail: a fragment's data starts after its
header. -/
def tailSpec : ipv6.Tail → Ipv6Tail
  | .Upper pr a => .upper pr.val a.val
  | .Ipsec pr a => .ipsec pr.val a.val
  | .NoNext a => .noNext a.val
  | .Fragment a => .fragmentData (a.val + 8)


/-- A Rust step against the spec walk `cw` and option-limit walk `lim` from `pos`. -/
def StepRel (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (cw : ChainWalk) (lim : Option Nat) (pos : Nat) : ipv6.Step → Prop
  | .Next n a f => pos < a.val ∧ a.val ≤ bd.end.val ∧
      (WC cfg p bd n.val f.val false a.val).result = cw.result ∧
      (∀ e ∈ (WC cfg p bd n.val f.val false a.val).soft, e ∈ cw.soft) ∧
      WL cfg p bd n.val f.val false a.val = lim
  | .End t => cw.result = .ok (tailSpec t) ∧ lim = none
  | .Refused (.OptionLimit q) => lim = some q.val
  | .Refused e => (match spec6 e with | some err => Refuses cw err | none => False) ∧ lim = none

end Ipv6WalkInternal

theorem be16_segk (b : Bytes) (a e k : Nat) (h : a + k + 1 < e) :
    be16 (seg b a e) k = be16 b (a + k) := by
  rw [be16_eq, be16_eq, byteAt_segk _ _ _ _ (by omega), byteAt_segk _ _ _ _ (by omega)]
  rfl

theorem be32_segk (b : Bytes) (a e k : Nat) (h : a + k + 3 < e) :
    be32 (seg b a e) k = be32 b (a + k) := by
  rw [be32_eq, be32_eq, byteAt_segk _ _ _ _ (by omega), byteAt_segk _ _ _ _ (by omega),
    byteAt_segk _ _ _ _ (by omega), byteAt_segk _ _ _ _ (by omega)]
  simp only [Nat.add_assoc]

/-! ## Runs that need more than the packet to answer -/

/-- Every answer of `m` satisfies `Q`, and `m` answers when `T` holds. -/
def Walks (m : Result ipv6.Step) (Q : ipv6.Step → Prop) (T : Prop) : Prop :=
  (∀ s, m = ok s → Q s) ∧ (T → ∃ s, m = ok s)

theorem walks_ok {s : ipv6.Step} {Q : ipv6.Step → Prop} {T : Prop} (h : Q s) : Walks (ok s) Q T :=
  ⟨fun _ e => by simp only [ok.injEq] at e; exact e ▸ h, fun _ => ⟨s, rfl⟩⟩

theorem walks_bind {α : Type} {m : Result α} {k : α → Result ipv6.Step} {P : α → Prop}
    {Q : ipv6.Step → Prop} {T : Prop} (means : ∀ x, m = ok x → P x) (answers : T → ∃ x, m = ok x)
    (next : ∀ x, P x → Walks (k x) Q T) : Walks (do let x ← m; k x) Q T := by
  cases run : m with
  | ret x => simpa only [bind_ok] using next x (means x run)
  | div => exact ⟨fun s e => by simp at e, fun t => by obtain ⟨x, e⟩ := answers t; simp [run] at e⟩
  | vis _ _ => exact ⟨fun s e => by simp at e, fun t => by obtain ⟨x, e⟩ := answers t; simp [run] at e⟩

theorem walks_step {α : Type} {m : Result α} {k : α → Result ipv6.Step} {P : α → Prop}
    {Q : ipv6.Step → Prop} {T : Prop} (spec : m ⦃ x => P x ⦄) (next : ∀ x, P x → Walks (k x) Q T) :
    Walks (do let x ← m; k x) Q T := by
  obtain ⟨x, run, holds⟩ := ok_of_spec spec
  exact walks_bind (fun y e => by rw [run, ok.injEq] at e; exact e ▸ holds) (fun _ => ⟨x, run⟩) next

theorem walks_mono {m : Result ipv6.Step} {P Q : ipv6.Step → Prop} {T : Prop} (h : Walks m P T)
    (weaker : ∀ s, P s → Q s) : Walks m Q T :=
  ⟨fun s run => weaker s (h.1 s run), h.2⟩

theorem walks_of_spec {m : Result ipv6.Step} {P : ipv6.Step → Prop} {T : Prop} (h : m ⦃ s => P s ⦄) :
    Walks m P T := by
  obtain ⟨s, run, holds⟩ := ok_of_spec h
  exact ⟨fun s' run' => by rw [run, ok.injEq] at run'; exact run' ▸ holds, fun _ => ⟨s, run⟩⟩

end Ipv6Walk
