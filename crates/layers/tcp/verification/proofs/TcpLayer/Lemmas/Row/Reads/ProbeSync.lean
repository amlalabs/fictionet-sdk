import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList

/-! # The probe record of a row (`ProbeSync`)

`effProbeSent a p`: an effective zero-window probe (`isEffProbe`, RFC 9293
section 3.8.6.1: text or a FIN at SND.UNA while the effective window is
zero) is on the protocol log `p`, and no processed ACK opening the
window (`opensWindow`) came after the last one.

`ProbeSync row inc` ties the row's native probe marks to the log:
`retrans.probe_seen` is set exactly when `effProbeSent` holds, and the probes
are marked answered only after one was seen. A record in TIME-WAIT keeps its
marks whatever the peer's window does, so there the marks say nothing. It is
the row read `probe_sync`.

* `effProbeSent_snoc`: `effProbeSent` after one more event;
* `probeSync_of_same`: the record of a step that keeps the marks, the state
  and `effProbeSent`.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoProcAlive

theorem withPrefixAux_length (acc l : List Event) : (withPrefixAux acc l).length = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons e r ih => simp only [withPrefixAux, List.length_cons, ih]

theorem withPrefix_length (p : List Event) : (withPrefix p).length = p.length :=
  withPrefixAux_length [] p

theorem withPrefixAux_fst_length (acc l : List Event) :
    ∀ pe ∈ withPrefixAux acc l, pe.1.length < acc.length + l.length := by
  induction l generalizing acc with
  | nil => intro pe h; cases h
  | cons e r ih =>
    intro pe h
    simp only [withPrefixAux, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih (acc ++ [e]) pe h
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega

theorem withPrefix_fst_length {p : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefix p) : pe.1.length < p.length := by
  have := withPrefixAux_fst_length [] p pe h
  simpa using this

/-- The entry `pe` of `withPrefix` is an effective zero-window probe
(`isEffProbe`, RFC 9293 section 3.8.6.1) sent after the entries before it. -/
def isEffProbeEv (a : Agreed) (pe : List Event × Event) : Bool :=
  match pe.2 with
  | .sent x => isEffProbe a pe.1 x.seg
  | _ => false

/-- Some effective zero-window probe was sent on `p`, and no processed ACK
that opened the window (`opensWindow`) came after the last one. -/
def effProbeSent (a : Agreed) (p : List Event) : Bool :=
  match ((withPrefix p).filter (isEffProbeEv a)).getLast? with
  | none => false
  | some last => !(((withPrefix p).drop (last.1.length + 1)).any fun pe => opensWindow a pe.1 pe.2)


/-- `effProbeSent` after one more event `e`: set by an effective probe,
cleared by a processed ACK that opens the window, kept otherwise. -/
theorem effProbeSent_snoc (a : Agreed) (p : List Event) (e : Event) :
    effProbeSent a (p ++ [e]) =
      (isEffProbeEv a (p, e) || (!opensWindow a p e && effProbeSent a p)) := by
  unfold effProbeSent
  rw [withPrefix_snoc_inv, List.filter_append]
  cases hev : isEffProbeEv a (p, e)
  · have hnil : [(p, e)].filter (isEffProbeEv a) = [] := by simp [hev]
    rw [hnil, List.append_nil]
    simp only [Bool.false_or]
    split
    · simp
    · next last found =>
      have hin := (List.mem_filter.mp (List.mem_of_getLast? found)).1
      have hlen : last.1.length + 1 ≤ (withPrefix p).length := by
        rw [withPrefix_length]
        exact withPrefix_fst_length hin
      rw [List.drop_append_of_le_length hlen, List.any_append]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or]
      rw [Bool.and_comm]
  · have hone : [(p, e)].filter (isEffProbeEv a) = [(p, e)] := by simp [hev]
    rw [hone, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp only [List.getLast?_singleton, Bool.true_or]
    have hlen : p.length + 1 = (withPrefix p ++ [(p, e)]).length := by
      simp [withPrefix_length]
    rw [hlen, List.drop_length]
    rfl

/-- `effProbeSent` past an event that is no effective probe and opens no
window. -/
theorem effProbeSent_snoc_quiet (a : Agreed) (p : List Event) (e : Event)
    (hp : isEffProbeEv a (p, e) = false) (ho : opensWindow a p e = false) :
    effProbeSent a (p ++ [e]) = effProbeSent a p := by
  rw [effProbeSent_snoc, hp, ho]
  simp

/-- `effProbeSent` past events that are neither segments sent nor processed
ACKs received. -/
theorem effProbeSent_append_quiet (a : Agreed) (p es : List Event)
    (hq : ∀ e ∈ es, (∀ x, e ≠ .sent x) ∧
      ∀ r, e = .received r → (r.seg.header.flags.ack && r.d.action == .process) = false) :
    effProbeSent a (p ++ es) = effProbeSent a p := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton rest e ih =>
    have he := hq e (List.mem_append_right _ (List.mem_singleton_self _))
    rw [← List.append_assoc, effProbeSent_snoc_quiet, ih (fun e' h => hq e' (List.mem_append_left _ h))]
    · cases e with
      | sent x => exact absurd rfl (he.1 x)
      | _ => rfl
    · cases e with
      | received r =>
        have h0 := he.2 r rfl
        simp only [opensWindow]
        rw [h0, Bool.false_and]
      | _ => rfl


/-- No effective probe on the log: `effProbeSent` is false. -/
theorem effProbeSent_of_none (a : Agreed) (p : List Event)
    (h : ∀ pe ∈ withPrefix p, isEffProbeEv a pe = false) : effProbeSent a p = false := by
  unfold effProbeSent
  have hnil : (withPrefix p).filter (isEffProbeEv a) = [] :=
    List.filter_eq_nil_iff.mpr (fun pe hm hv => by rw [h pe hm] at hv; cases hv)
  rw [hnil]
  rfl

/-- `effProbeSent` under two `Agreed`s that read every effective probe and
every window opening of the log alike. -/
theorem effProbeSent_congr (a a' : Agreed) (p : List Event)
    (h : ∀ pe ∈ withPrefix p, isEffProbeEv a pe = isEffProbeEv a' pe ∧
      opensWindow a pe.1 pe.2 = opensWindow a' pe.1 pe.2) :
    effProbeSent a p = effProbeSent a' p := by
  unfold effProbeSent
  have hf : (withPrefix p).filter (isEffProbeEv a) = (withPrefix p).filter (isEffProbeEv a') :=
    List.filter_congr (fun pe hm => (h pe hm).1)
  rw [hf]
  split
  · rfl
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨pe, hm, hv⟩
      exact ⟨pe, hm, (h pe (List.mem_of_mem_drop hm)).2 ▸ hv⟩
    · rintro ⟨pe, hm, hv⟩
      exact ⟨pe, hm, (h pe (List.mem_of_mem_drop hm)).2.symm ▸ hv⟩

end TcpLayerTopDataGeneralGoProcAlive

namespace TcpLayerTopDataGeneralGoProcProbe

open TcpLayerTopDataGeneralGoProcAlive (effProbeSent)

/-- The native zero-window probe marks of `row` against the log of `inc`. -/
def ProbeSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait →
    (row.retrans.probe_seen = true ↔ effProbeSent inc.agreed inc.proto = true) ∧
    (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true)

end TcpLayerTopDataGeneralGoProcProbe

namespace TcpLayerTopRowReads

open TcpLayerTopDataGeneralGoProcAlive (effProbeSent)
open TcpLayerTopDataGeneralGoProcProbe (ProbeSync)

/-- The probe record of a step that keeps the state, the probe marks and `effProbeSent`. -/
theorem probeSync_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : ProbeSync row inc) (state : row'.state = row.state)
    (seen : row'.retrans.probe_seen = row.retrans.probe_seen)
    (answered : row'.probe_answered = row.probe_answered)
    (eff : effProbeSent inc'.agreed inc'.proto = effProbeSent inc.agreed inc.proto) :
    ProbeSync row' inc' := by
  intro four live
  rw [seen, answered, eff]
  exact old (state ▸ four) (state ▸ live)

/-- `effProbeSent` after a received segment that is not a processed ACK. -/
theorem effProbeSent_snoc_received_quiet (a : Agreed) (p : List Event) (x : Rx)
    (h : (x.seg.header.flags.ack && x.d.action == .process) = false) :
    TcpLayerTopDataGeneralGoProcAlive.effProbeSent a (p ++ [.received x]) =
      TcpLayerTopDataGeneralGoProcAlive.effProbeSent a p :=
  TcpLayerTopDataGeneralGoProcAlive.effProbeSent_snoc_quiet a p _ rfl
    (by simp only [opensWindow]; rw [h, Bool.false_and])

/-- The probe record of a row with no probe mark and no probe answer, on a
log with no effective probe outstanding. -/
theorem probeSync_of_fresh {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (seen : row.retrans.probe_seen = false) (answered : row.probe_answered ≠ conn.Answered.Yes)
    (eff : effProbeSent inc.agreed inc.proto = false) : ProbeSync row inc := by
  intro _ _
  rw [seen, eff]
  exact ⟨Iff.rfl, fun h => absurd h answered⟩

/-- No effective probe on a log of one received segment. -/
theorem effProbeSent_received_one (a : Agreed) (x : Rx) :
    effProbeSent a [.received x] = false := by
  have h := TcpLayerTopDataGeneralGoProcAlive.effProbeSent_snoc a [] (.received x)
  rw [List.nil_append] at h
  rw [h]
  simp [TcpLayerTopDataGeneralGoProcAlive.isEffProbeEv, TcpLayerTopDataGeneralGoProcAlive.effProbeSent,
    withPrefix, withPrefixAux]

end TcpLayerTopRowReads
