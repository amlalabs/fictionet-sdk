import UdpLayer.Inv.Sim
import UdpLayer.Record.HeldFacts
import RfcFormUdp.ResolutionForm

/-! # A held send refused up

A queued send `pull` refuses goes up under `rfc/udp`'s `failSend` while the
bootstrap permission it was made under holds, and under `failEnded`, with the
permission off, once that permission has ended (`Taken.ended`, an entry
`SourceCheck::Revoked`). `heldFacts` is the send facts each is judged under
and `refuseEv` the event; `refuseEv_step` is its run step. `SendOf.not_ended`
and `SendOf.not_ended_of_boot` read when an entry stands for a send whose
permission has not ended. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

/-- The event refusing a held send up: `failSend` while its permission holds,
`failEnded` once it ended. -/
def refuseEv (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest) (rep : Option Udp.Host.Address)
    (ended : Bool) (r : Udp.Host.SendRefusal) : Udp.Host.Ev Msg :=
  if ended then .failEnded f req rep r else .failSend f req rep r

theorem refuseEv_step {q : Udp.Host.Run} {f : Udp.Host.SendFacts} {req : Udp.Host.SendRequest}
    {rep : Option Udp.Host.Address} {slot : Nat} {ended : Bool} {r : Udp.Host.SendRefusal}
    {pre post : List Udp.Host.Taken}
    (split : q.sending = pre ++ ⟨req, rep, slot, ended⟩ :: post)
    (refusal : Udp.Host.RefusalAllowed (heldFacts f ended) req r) :
    Udp.Host.RunStep (Message := Msg) q (refuseEv f req rep ended r) { q with sending := pre ++ post } := by
  cases ended
  · exact Udp.Host.runStep_failSend_iff.mpr
      { held := ⟨pre, slot, post, split, rfl⟩, step := ⟨refusal, rfl⟩, errors := rfl,
        ephemeral_binds := rfl, sockets := rfl }
  · exact Udp.Host.runStep_failEnded_iff.mpr
      { held := ⟨pre, slot, post, split, rfl⟩, step := ⟨refusal, rfl⟩, errors := rfl,
        ephemeral_binds := rfl, sockets := rfl }

/-- A refusal step taken again on another split of the same sends taken. -/
theorem refuseEv_reindex {q q' : Udp.Host.Run} {f : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {slot : Nat} {ended : Bool}
    {r : Udp.Host.SendRefusal} {pre post : List Udp.Host.Taken}
    (step : Udp.Host.RunStep (Message := Msg) q (refuseEv f req rep ended r) q')
    (split : q.sending = pre ++ ⟨req, rep, slot, ended⟩ :: post) :
    Udp.Host.RunStep (Message := Msg) q (refuseEv f req rep ended r)
      { q' with sending := pre ++ post } := by
  cases ended
  · have fields := Udp.Host.runStep_failSend_iff.mp step
    exact Udp.Host.runStep_failSend_iff.mpr { fields with held := ⟨pre, slot, post, split, rfl⟩ }
  · have fields := Udp.Host.runStep_failEnded_iff.mp step
    exact Udp.Host.runStep_failEnded_iff.mpr { fields with held := ⟨pre, slot, post, split, rfl⟩ }

theorem refuseEv_ne_deliver (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) (ended : Bool) (r : Udp.Host.SendRefusal)
    (reason : StackBoundary.SendRefusal) : refuseEv f req rep ended r ≠ .deliverError reason := by
  cases ended <;> exact fun h => by cases h

theorem refuseEv_factual {facts : Udp.Host.Facts} {q : Udp.Host.Run} {f : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {ended : Bool}
    {r : Udp.Host.SendRefusal}
    (h : f = facts.sendFacts q.host.ports q.host.bootstrap req) :
    (refuseEv f req rep ended r).Factual facts q := by
  cases ended <;> exact h

theorem refuseEv_up (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) (ended : Bool) (r : Udp.Host.SendRefusal) :
    (refuseEv f req rep ended r).up = [.result (.send (.refused r))] := by
  cases ended <;> rfl

theorem refuseEv_below (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) (ended : Bool) (r : Udp.Host.SendRefusal) :
    (refuseEv f req rep ended r).below = [] := by
  cases ended <;> rfl

theorem refuseEv_above (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) (ended : Bool) (r : Udp.Host.SendRefusal) :
    (refuseEv f req rep ended r).above = [] := by
  cases ended <;> rfl

theorem refuseEv_down (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) (ended : Bool) (r : Udp.Host.SendRefusal) :
    (refuseEv f req rep ended r).down = [] := by
  cases ended <;> rfl

/-- The occurrence of a held send refused up leaves the occurrences. -/
theorem refuseEv_pending {host : Udp.Host.State} {f : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {ended : Bool}
    {r : Udp.Host.SendRefusal} {earlier later : List Udp.Host.PendingSend}
    {packet : Udp.Host.PendingSend} (key : packet.requestAndSource = (req, rep))
    (hend : packet.ended = ended) (pending : packet.resolution.isFailed = false) :
    Udp.Host.pendingSendsStep host (refuseEv f req rep ended r) (earlier ++ packet :: later)
      (earlier ++ later) := by
  cases ended <;> exact ⟨earlier, packet, later, rfl, key, hend, pending, rfl⟩

/-- An entry that is revoked names the unspecified address. -/
theorem unspecOf_of_revoked {m : Meta} (ended : revokedEntry m = true) : unspecOf m.entry = true := by
  revert ended
  unfold revokedEntry
  rcases m.entry with ⟨_, check, _, _, _, _⟩ | _ <;> (try cases check) <;> simp [unspecOf]

/-- An entry from 0.0.0.0 under a bootstrap permission, ended or not, was queued as `BootSource` says. -/
theorem SendOf.boot {c : Cfg} {pay : List U8} {m : Meta} {t : Udp.Host.Taken}
    (h : SendOf c pay m t) (unspecified : unspecOf m.entry = true) : BootSource c m t.req .Unspecified := by
  obtain ⟨o, out⟩ := h.outbound
  rw [out.entry] at unspecified
  cases out.source with
  | named specified not_revoked => cases is : o.check <;> simp_all [unspecOf]
  | boot boot => exact boot.unspecified ▸ boot
  | revoked ended => exact ended.boot
  | unnamed checked => rcases checked with is | is <;> simp [is, unspecOf] at unspecified

/-- An entry that carries no bootstrap mark the configuration honours stands
for a send whose permission has not ended. -/
theorem SendOf.not_ended {c : Cfg} {pay : List U8} {m : Meta} {t : Udp.Host.Taken}
    (h : SendOf c pay m t) (hU : (unspecOf m.entry && acquiringOf c.boot) = false) :
    t.ended = false := by
  rw [h.ended, Bool.eq_false_iff]
  intro ended
  have marked := unspecOf_of_revoked ended
  simp [marked, (h.boot marked).acquiring, acquiringOf] at hU

/-- A send whose bootstrap permission ended is refused `SourceNotLocal` under
send facts without the permission: it names 0.0.0.0. -/
theorem SendOf.ended_not_local {c : Cfg} {pay : List U8} {m : Meta} {t : Udp.Host.Taken}
    (h : SendOf c pay m t) (hend : t.ended = true) (f : Udp.Host.SendFacts)
    (hb : f.bootstrap = false) : Udp.Host.RefusalAllowed f t.req .sourceNotLocal := by
  have boot := h.boot (unspecOf_of_revoked (h.ended ▸ hend))
  refine ⟨toAddress m.local, boot.asked, ?_⟩
  rintro (⟨-, -, not_zero⟩ | initializing)
  · simp [boot.zero] at not_zero
  · simp [Udp.Host.InitializationSend, hb] at initializing

/-- An entry from 0.0.0.0 whose permission has not ended carries no
`SourceCheck::Revoked`: it is `SourceCheck::Unspecified`. -/
theorem bootOf_of_not_revoked {m : Meta} (hu : unspecOf m.entry = true)
    (hr : revokedEntry m = false) : bootOf m.entry = true := by
  revert hu hr
  unfold revokedEntry
  cases m.entry with
  | Outbound _ sc _ _ _ _ => cases sc <;> simp [unspecOf, bootOf]
  | Datagram _ _ _ => simp [unspecOf]

/-- An entry under a bootstrap permission that has not ended
(`SourceCheck::Unspecified`) stands for a send whose permission has not ended. -/
theorem SendOf.not_ended_of_boot {c : Cfg} {pay : List U8} {m : Meta} {t : Udp.Host.Taken}
    (h : SendOf c pay m t) (hb : bootOf m.entry = true) : t.ended = false := by
  rw [h.ended]
  unfold revokedEntry
  revert hb
  unfold bootOf
  rcases m.entry with ⟨_, sc, _, _, _⟩ | _ <;> (try cases sc) <;> simp

end UdpLayerSim
