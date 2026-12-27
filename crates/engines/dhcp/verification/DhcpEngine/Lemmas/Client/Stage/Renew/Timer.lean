import DhcpEngine.Lemmas.Client.Stage.Renew.Trace
import DhcpEngine.Effect.Client.FireTimer

/-! # What a due T1, T2 or retransmission timer says about the client

`Client.timer` answers `Renew` only in BOUND at T1 before the expiry,
`Rebind` only in RENEWING at T2 before the expiry, and `Retry` only with no
lease under check, at the retransmission moment, before the expiry and (in
RENEWING) before T2, in a phase that retransmits. `Client.fire` then runs
`Client.begin_renewal` or, with output room, `Client.retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes reached_spec)

namespace DhcpClientStageRenew

open DhcpClientView

section Timer

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

/-- `Client.timer` answering `t` (not an expiry or a choice): no lease or
an unexpired one, no lease under check (a lease under check answers no
timer but its expiry, T1 and T2), and `Client.timer_after_expiry`'s answer. -/
theorem timer_after_cases (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (hx : t ≠ .Expire) (hcx : t ≠ .CandidateExpire)
    (h : Client.timer asRef cl inst c = ok (some t)) :
    (∀ l, c.lease = some l → reachedB c.now l.expires = false) ∧
    ∃ cand t2 t1,
      (c.lease = none → t2 = false ∧ t1 = false) ∧
      (∀ l, c.lease = some l → t2 = reachedB c.now l.t2 ∧ t1 = reachedB c.now l.t1) ∧
      (cand = false → c.candidate = none) ∧
      Client.timer_after_expiry asRef cl inst c cand t2 t1 = ok (some t) := by
  obtain ⟨expired, t2, t1, ⟨hread, hexp, hrest⟩⟩ := timer_split asRef cl inst c _ h
  cases expired with
  | true => exact absurd (Option.some.inj (hexp rfl)) hx
  | false =>
    obtain ⟨hce, hcs, hcn⟩ := hrest rfl
    refine ⟨fun l hl => (hread.some_case l hl).1.symm, ?_⟩
    cases hc : c.candidate with
    | none =>
      exact ⟨false, t2, t1, ⟨fun hl => ⟨(hread.none_case hl).2.1, (hread.none_case hl).2.2⟩,
        fun l hl => ⟨(hread.some_case l hl).2.1, (hread.some_case l hl).2.2⟩,
        fun _ => rfl, hcn hc⟩⟩
    | some l =>
      cases hr : reachedB c.now l.expires with
      | true => exact absurd (Option.some.inj (hce l hc hr)) hcx
      | false =>
        exact ⟨true, t2, t1, ⟨fun hl => ⟨(hread.none_case hl).2.1, (hread.none_case hl).2.2⟩,
          fun l hl => ⟨(hread.some_case l hl).2.1, (hread.some_case l hl).2.2⟩,
          nofun, hcs l hc hr⟩⟩

/-- A due T1: BOUND, a lease at T1, unexpired. -/
theorem timer_renew_inv (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Renew)) :
    c.phase = .Bound ∧ ∃ l, c.lease = some l ∧ reachedB c.now l.expires = false ∧
      reachedB c.now l.t1 = true := by
  obtain ⟨hexp, cand, t2, ⟨t1, hnone, hsome, ⟨-, htae⟩⟩⟩ :=
    timer_after_cases asRef cl inst c .Renew nofun nofun h
  rcases tae_cases asRef cl inst c cand t2 t1 .Renew nofun htae with
    ⟨hp, ht1, -⟩ | ⟨-, -, hr⟩ | ⟨-, -, -, ⟨-, hr⟩⟩
  · refine ⟨hp, ?_⟩
    cases hl : c.lease with
    | none => rw [(hnone hl).2] at ht1; cases ht1
    | some l => exact ⟨l, rfl, hexp l hl, (hsome l hl).2 ▸ ht1⟩
  · cases hr
  · rcases (retry_timer_cases asRef cl inst c _ hr).1 with h' | h' | h' | h' <;> cases h'

/-- A due T2: RENEWING, a lease at T2, unexpired. -/
theorem timer_rebind_inv (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Rebind)) :
    c.phase = .Renewing ∧ ∃ l, c.lease = some l ∧ reachedB c.now l.expires = false ∧
      reachedB c.now l.t2 = true := by
  obtain ⟨hexp, cand, t2, ⟨t1, hnone, hsome, ⟨-, htae⟩⟩⟩ :=
    timer_after_cases asRef cl inst c .Rebind nofun nofun h
  rcases tae_cases asRef cl inst c cand t2 t1 .Rebind nofun htae with
    ⟨-, -, hr⟩ | ⟨hp, ht2, -⟩ | ⟨-, -, -, ⟨-, hr⟩⟩
  · cases hr
  · refine ⟨hp, ?_⟩
    cases hl : c.lease with
    | none => rw [(hnone hl).1] at ht2; cases ht2
    | some l => exact ⟨l, rfl, hexp l hl, (hsome l hl).1 ▸ ht2⟩
  · rcases (retry_timer_cases asRef cl inst c _ hr).1 with h' | h' | h' | h' <;> cases h'

/-- A due retransmission: no lease under check, the moment come, no lease
or an unexpired one (in BOUND not at T1, in RENEWING not at T2), in a phase
with an exchange. -/
theorem timer_retry_inv (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Retry)) :
    c.candidate = none ∧ reachedB c.now c.next_at = true ∧
    (∀ l, c.lease = some l → reachedB c.now l.expires = false ∧
      (c.phase = .Renewing → reachedB c.now l.t2 = false)) ∧
    (c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
      c.phase = .Renewing ∨ c.phase = .Rebinding ∨ c.phase = .Informing) := by
  obtain ⟨hexp, cand, t2, ⟨t1, -, hsome, ⟨hcand, htae⟩⟩⟩ :=
    timer_after_cases asRef cl inst c .Retry nofun nofun h
  rcases tae_cases asRef cl inst c cand t2 t1 .Retry nofun htae with
    ⟨-, -, hr⟩ | ⟨-, -, hr⟩ | ⟨-, hrn, hc, ⟨hnext, hr⟩⟩
  · cases hr
  · cases hr
  · refine ⟨hcand hc, hnext, fun l hl => ⟨hexp l hl, fun hp => (hsome l hl).1 ▸ hrn hp⟩,
      (retry_timer_cases asRef cl inst c _ hr).2 rfl⟩

end Timer

end DhcpClientStageRenew

