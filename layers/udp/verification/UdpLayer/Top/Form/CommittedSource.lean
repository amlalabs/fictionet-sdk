import UdpLayer.Lemmas.Sim.HeldRefusal

/-! # A queued send judged at the source reported for it

`RetainedSendAllowed` is `Udp.Host.SendAllowed` with the source that was reported when the send was
taken, under the facts of now: the source is not selected again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- Bind a previously accepted request's source field to its committed reported
source while leaving `t.req` and `t.source` in `Taken` unchanged. -/
def committedReq (req : Udp.Host.SendRequest) (rep : Option Udp.Host.Address) :
    Udp.Host.SendRequest :=
  match rep with
  | some a => { req with source := some a }
  | none => req

/-- Additive proposed permission for completing a previously accepted send `t`
under live `SendFacts` `fNow` without re-running `GET_SRCADDR`. -/
def RetainedSendAllowed (fNow : Udp.Host.SendFacts) (t : Udp.Host.Taken) :
    Udp.Host.SendOutcome → Prop :=
  Udp.Host.SendAllowed (heldFacts fNow t.ended) (committedReq t.req t.source)

theorem sendFits_committedReq (fNow : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) :
    Udp.Host.SendFits fNow (committedReq req rep) ↔ Udp.Host.SendFits fNow req := by
  cases rep <;> rfl

/-- On every send already covered by the existing model (`t.req.source = some src`,
or `t.req.source = none` with `fNow.chosenSource = some src`) and on
`.refused .doesNotFit` in all cases, `RetainedSendAllowed` agrees identically
with existing `SendAllowed`. -/
theorem retainedSendAllowed_agrees_with_existing_on_compatible
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) :
    (RetainedSendAllowed fNow t (.refused .doesNotFit) ↔
      Udp.Host.SendAllowed (heldFacts fNow t.ended) t.req (.refused .doesNotFit)) ∧
    (t.req.source = some src →
      ∀ out, RetainedSendAllowed fNow t out ↔ Udp.Host.SendAllowed (heldFacts fNow t.ended) t.req out) ∧
    (t.req.source = none → fNow.chosenSource = some src →
      ∀ o, RetainedSendAllowed fNow t (.sent o (some src)) ↔
        Udp.Host.SendAllowed (heldFacts fNow t.ended) t.req (.sent o (some src))) := by
  rcases t with ⟨req, rep, ended⟩
  dsimp only at hRep ⊢; subst hRep
  refine ⟨by simp only [RetainedSendAllowed, Udp.Host.SendAllowed, Udp.Host.RefusalAllowed, sendFits_committedReq],
    fun hReq out => ?_, fun hNone hCh o => ?_⟩
  · have hEq : committedReq req (some src) = req := by cases req; dsimp only [committedReq] at hReq ⊢; rw [hReq]
    simp only [RetainedSendAllowed, hEq]
  · have hSrcEq : Udp.Host.sendSource (heldFacts fNow ended) (committedReq req (some src)) =
        Udp.Host.sendSource (heldFacts fNow ended) req := by
      cases ended <;> simp [committedReq, Udp.Host.sendSource, heldFacts, hNone, hCh]
    simp only [RetainedSendAllowed, Udp.Host.SendAllowed, hSrcEq, sendFits_committedReq, Udp.Host.sendCtx]
    rfl

/-- Under the proposed `RetainedSendAllowed`, every fitting ordinary send whose
historical source was removed (both explicit and implicit `t.req.source`) is
refused with `.sourceNotLocal` (matching a corrected `Udp::unsendable`). -/
theorem retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) (hZero : src.zero = false)
    (hLost : src ∉ fNow.hostAddresses) :
    RetainedSendAllowed fNow t (.refused .sourceNotLocal) := by
  refine ⟨src, by rw [hRep]; rfl, ?_⟩
  rintro (⟨hMem, _, _⟩ | hInit)
  · cases hE : t.ended <;> simp only [hE, heldFacts] at hMem <;> exact hLost hMem
  · simp [Udp.Host.InitializationSend, hZero] at hInit

/-- Under `RetainedSendAllowed`, a queued send whose committed ordinary source
was withdrawn (`src.zero = false ∧ src ∉ fNow.hostAddresses`) can never be
transmitted with ANY IP packet or ANY reported source (neither from the
withdrawn address nor by reselecting another address). -/
theorem retainedSendAllowed_never_sends_withdrawn_any
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) (hZero : src.zero = false)
    (hLost : src ∉ fNow.hostAddresses) (out : Udp.Host.IpSend)
    (rep : Option Udp.Host.Address) :
    ¬ RetainedSendAllowed fNow t (.sent out rep) := by
  rintro ⟨s, _, _, _, _, _, _, _, _, hSendSrc, _, hSrcOk, _, _, _⟩
  rw [hRep] at hSendSrc
  simp only [committedReq, Udp.Host.sendSource, Option.some.injEq] at hSendSrc
  subst hSendSrc
  rcases hSrcOk with ⟨hMem, _, _⟩ | hInit
  · cases hE : t.ended <;> simp only [hE, heldFacts] at hMem <;> exact hLost hMem
  · simp [Udp.Host.InitializationSend, hZero] at hInit

/-- Under `RetainedSendAllowed`, a fitting queued send (`SendFits fNow t.req`)
can never be refused with `.doesNotFit`. -/
theorem retainedSendAllowed_forbids_doesNotFit_when_fits
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken}
    (hFits : Udp.Host.SendFits fNow t.req) :
    ¬ RetainedSendAllowed fNow t (.refused .doesNotFit) := by
  intro hRef
  cases hE : t.ended with
  | false =>
    rw [RetainedSendAllowed, hE] at hRef
    exact hRef ((sendFits_committedReq fNow t.req t.source).mpr hFits)
  | true =>
    rw [RetainedSendAllowed, hE] at hRef
    exact hRef ((sendFits_committedReq (heldFacts fNow true) t.req t.source).mpr hFits)

end UdpLayerTop
