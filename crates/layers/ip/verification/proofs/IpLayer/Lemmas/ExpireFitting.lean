import IpLayer.Lemmas.ReportDropRuns
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # Expiry preserves a queue whose head fits -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerFrontFitting IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The event frees a slot in the reassembly table. -/
def endsReassembly : Whole.Ev → Bool
  | .expireReasm4 .. | .expireReasm6 .. => true
  | _ => false

/-- The head, if present, fits the path at the limits in the record. -/
def ExpiryHeadFits (hc : HostConfig) (q : Whole.State) : Prop :=
  ∀ f rest, q.owed = f :: rest → outgrown (q.cfg6 hc) q.paths f = false

/-- With a fitting head, expiry only appends reports and keeps the head fitting. -/
structure KeepsFitting (hc : HostConfig) (q q' : Whole.State) (es : List Whole.Ev) : Prop where
  head : ExpiryHeadFits hc q'
  append : ∃ more, q'.owed = q.owed ++ more ∧ ∀ f ∈ more, f.bytes.length ≤ 1280
  ends : es.countP endsReassembly = es.length

theorem keepsFitting_one {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q left q' : Whole.State}
    {drops more : List StackBoundary.Frame} {t : Nat} {ev : Whole.Ev}
    (inv : IpInv mem c e4 e6 g4 g6 s' q') (append : q'.owed = left.owed ++ more)
    (paths : q'.paths = q.paths) (cfg : q'.cfg6 (hostOf c e4 e6 g4 g6) = q.cfg6 (hostOf c e4 e6 g4 g6))
    (prefix_ : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (drops.map (Whole.Ev.outTooBig t)) left)
    (small : ∀ f ∈ more, f.bytes.length ≤ 1280) (ends : endsReassembly ev = true)
    (fit : ExpiryHeadFits (hostOf c e4 e6 g4 g6) q) :
    KeepsFitting (hostOf c e4 e6 g4 g6) q q' (drops.map (Whole.Ev.outTooBig t) ++ [ev]) := by
  obtain ⟨ordered, long, _⟩ := outTooBig_runs prefix_ drops rfl
  have empty : drops = [] := by
    cases drops with
    | nil => rfl
    | cons f rest =>
      have fits := fit f _ ordered
      rw [long f (List.mem_cons_self)] at fits
      cases fits
  rw [empty, List.nil_append] at ordered
  rw [← ordered] at append
  refine ⟨?_, ⟨more, append, small⟩, by simp [empty, ends]⟩
  intro f rest first
  cases source : q.owed with
  | nil =>
    have member : f ∈ q'.owed := first ▸ List.mem_cons_self
    have added : f ∈ more := by rwa [append, source, List.nil_append] at member
    have bound := (inv.owedOk f member).1
    have bytes := small f added
    unfold outgrown
    have fits := fitsCurrentLink6 (q := q') (k := Whole.key6 f.bytes) rfl inv.paths.2.1
      (Nat.le_min.mpr ⟨bound, bytes⟩) inv.pmax.mtu6_floor inv.pmax.mtu6_le
    rw [decide_eq_false (Nat.not_lt.mpr fits), Bool.and_false]
  | cons old tail =>
    have same : old :: (tail ++ more) = f :: rest := by
      rw [← List.cons_append, ← source, ← append, first]
    have head := (List.cons.inj same).1
    rw [paths, cfg, ← head]
    exact fit old tail source

end IpLayerExpire
