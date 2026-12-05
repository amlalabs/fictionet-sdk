import DnsEngine.Lemmas.Responder.Lookup.Built.Stage

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish

namespace DnsResponderLookupBuilt
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## The lookup's invariant -/

/-- Every RR of the reply comes from the RRs `held`, and every glue and other
address RR is an A or AAAA RR. -/
def AllFrom (held : List Dns.RR) (L : Secs) : Prop :=
  (∀ x ∈ L.all, FromZones held x) ∧
    ∀ x ∈ L.gl ++ L.ex, x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa

/-- The order of the sections. -/
def rank (part : responder.resolve.Part) : Nat :=
  match part with
  | .Answer => 0
  | .Authority => 1
  | .Glue => 2
  | .Extra => 3

theorem open_mono {L : Secs} {p q : responder.resolve.Part} (h : L.Open p) (hpq : rank p ≤ rank q) :
    L.Open q := by
  cases p <;> cases q <;> simp only [rank] at hpq <;> simp only [Secs.Open] at h ⊢ <;>
    first | omega | tauto

theorem open_add {L : Secs} {p : responder.resolve.Part} (x : Dns.RR) (h : L.Open p) :
    (L.add p x).Open p := by
  cases p <;> simp only [Secs.Open, Secs.add] at h ⊢ <;> exact h

theorem all_add (L : Secs) (p : responder.resolve.Part) (x : Dns.RR) (y : Dns.RR) :
    y ∈ (L.add p x).all ↔ y ∈ L.all ∨ y = x := by
  cases p <;> simp [Secs.all, Secs.add] <;> tauto

theorem allFrom_add {held : List Dns.RR} {L : Secs} {p : responder.resolve.Part} {x : Dns.RR}
    (h : AllFrom held L) (hx : FromZones held x)
    (ha : 2 ≤ rank p → x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa) :
    AllFrom held (L.add p x) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases (all_add L p x y).mp hy with hy | rfl
    · exact h.1 y hy
    · exact hx
  · have key : y ∈ L.gl ++ L.ex ∨ (y = x ∧ 2 ≤ rank p) := by
      cases p <;> simp [Secs.add, rank] at hy ⊢ <;> tauto
    rcases key with hy | ⟨rfl, h2⟩
    · exact h.2 y hy
    · exact ha h2

/-- The added row's kind for `allFrom_add`: an A or AAAA row when the
section is the glue or the other addresses. -/
def AddrRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (part : responder.resolve.Part) (i : Usize) : Prop :=
  2 ≤ rank part → ∀ hil : i.val < (recordRows MI s).length,
    ((recordRows MI s)[i.val]'hil).kind.val = 1 ∨ ((recordRows MI s)[i.val]'hil).kind.val = 28

theorem addrRow_low {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {part : responder.resolve.Part} (i : Usize) (h : rank part ≤ 1) : AddrRow MI s part i :=
  fun h2 => absurd h2 (by omega)

theorem addrRow_type {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {part : responder.resolve.Part} {i : Usize} (h : AddrRow MI s part i)
    (hil : i.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y) (n : Dns.Name) :
    2 ≤ rank part → ({ y with «name» := n } : Dns.RR).type.val = Dns.RRType.a ∨
      ({ y with «name» := n } : Dns.RR).type.val = Dns.RRType.aaaa := by
  intro h2
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
  show y.type.val = 1 ∨ y.type.val = 28
  rw [hty, DnsResponderStore.fin16_val]
  exact h h2 hil

/-- The rows `L` a reply stands for: built, from the zones, open after
`ph`. -/
structure InvRows (MI : responder.Memory M Z R B O S X) (held : List Dns.RR) (ph : responder.resolve.Part)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (L : Secs) : Prop where
  built : Built MI s rp L
  allFrom : AllFrom held L
  isOpen : L.Open ph

/-- What holds between the lookup's steps: the store invariant, the same RRs
held, and rows standing for RRs from them, the sections after `ph` empty. -/
structure Inv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) :
    Prop where
  good : DnsResponderStore.StoreGood MI config s
  data : (dataOf MI s).held = held
  rows : ∃ L, InvRows MI held ph s rp L


end DnsResponderLookupBuilt
