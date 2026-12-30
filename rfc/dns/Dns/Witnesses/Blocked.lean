import Dns.Witnesses.ProtoSpec

section

/-!
# NXDOMAIN for a blocked name

A server for `ex.` was told to block `ads.test.` and `foo.ex.` The first is outside its zone. A name below it may get NXDOMAIN, without AA
(`blocked_ok`). With AA it is refuted (`blocked_with_aa_rejected`), and so is NXDOMAIN for any other name outside the zone (`not_blocked_rejected`).
The second is in the zone. When the zone has the wildcard `*.ex.`, which covers it, the zone wins over the block, and NXDOMAIN is
refuted (`wildcard_wins`).
-/

namespace Dns.BlockedWitnesses
open Dns.Run Dns.Satisfiable Dns.AuditWitnesses Dns.ResponderWitnesses

/-- The server, with these records in its zone. -/
@[simp] def blocking (records : List RR) : Responder :=
  { responder with zones := [(zone, 1, records)], held := records, blocked := [nm ["ads", "test"], entWcQueryN] }

@[simp] def asks (n : Name) : Message := ⟨hdr 69 false 0 false false 0, [⟨n, 1, 1⟩], [], [], []⟩
/-- NXDOMAIN and nothing else, with the AA bit `aa`. -/
@[simp] def missing (n : Name) (aa : Bool) : Message := ⟨hdr 69 true 0 aa false 3, [⟨n, 1, 1⟩], [], [], []⟩

@[simp] def adN : Name := nm ["one", "ads", "test"]
@[simp] def otherN : Name := nm ["www", "test"]

theorem blocked_ok : ResponderFullOk (blocking configured) (asks adN) (missing adN false) := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide) nofun (by unfold AnswerRRSetsComplete; decide)
    (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_ (cnameLoopSignalled_of_no_cname (by decide))
    ⟨fun _ => ⟨_, List.mem_singleton_self _, adN, ⟨.question _ rfl, nofun⟩, .inr ⟨⟨_, List.mem_cons_self .., by decide⟩, by decide⟩⟩,
      (absurd · (by decide))⟩
  intro z held
  obtain rfl := List.mem_singleton.mp held
  exact servedZoneRules_of (triple_outside zoneStructure (by decide) (by decide)) (dsAtCutRules_of_no_cuts rfl) (referralRules_of_no_cuts rfl)

/-- `www.test.` is not at or below a blocked name. -/
theorem not_blocked_rejected : ¬ ResponderFullOk (blocking configured) (asks otherN) (missing otherN false) := by
  rintro ⟨-, -, -, -, -, -, -, -, gone, -⟩
  obtain ⟨_, isQuestion, n, ⟨led, -⟩, gone⟩ := gone rfl
  obtain rfl := List.mem_singleton.mp isQuestion
  have same : Name.Equiv n otherN := by
    clear gone
    induction led with
    | question _ same => exact same
    | cname _ _ mem => cases mem
    | equiv _ _ _ same ih => exact same.symm.trans ih
  have here (o : Name) : Name.AtOrBelow n o ↔ Name.AtOrBelow otherN o := by
    unfold Name.AtOrBelow
    rw [show Name.canon n = Name.canon otherN from same]
  rcases gone with ⟨_, held, _, inZone, _⟩ | ⟨⟨b, isBlocked, below⟩, _⟩
  · obtain rfl := List.mem_singleton.mp held
    exact absurd ((here _).mp inZone.1) (by decide)
  · exact (by decide : ∀ b ∈ (blocking configured).blocked, ¬ Name.AtOrBelow otherN b) b isBlocked ((here b).mp below)

/-- The server is no authority for a name outside its zones. -/
theorem blocked_with_aa_rejected : ¬ ResponderFullOk (blocking configured) (asks adN) (missing adN true) := fun rules =>
  absurd ((rules.2.2.1 rfl).1 _ (List.mem_singleton_self _)) (by decide)

/-- `*.ex.` covers the blocked name `foo.ex.`, so there is such a name. -/
theorem wildcard_wins : ¬ ResponderFullOk (blocking entWcZoneData) qEntWc rEntWcNx := fun rules =>
  have zones := rules.2.2.2.2.2.2.1 rfl (by decide) nofun (fun refused => absurd refused.2.1 (by decide)) (fun failed => absurd failed.1 (by decide))
  have noDs : ParentDsAt (blocking entWcZoneData).zones qEntWc (zone, 1, entWcZoneData) = False := eq_false (not_parentDsAt_of_type (by decide))
  crit03_neg_ent_wildcard_nx (noDs ▸ (zones _ (List.mem_singleton_self _)).2.1)

end Dns.BlockedWitnesses

end
