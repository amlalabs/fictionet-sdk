module
public import Http1Engine.Effect.Http1.Shared
import Http1Engine.Effect.Http1.Active
import all FictionetEngineHttp1.Groups.rules_Http1_give_down
@[expose] public section

/-! # Effect lemma for `rules.Http1.give_down` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.give_down`. -/
inductive GiveDownRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (out : Option (fictionet_interface_byte_stream.Command B)) : Prop where
  | empty (hf : s.front = none) (ho : out = none) (hs' : s' = { s with front := none })
  | octetsSplit (bytes : fictionet_core.byte_stream.octets.Octets B) (content : Bool)
      (hf : s.front = some (.Octets bytes content))
      (length : Usize) (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (i : Usize) (hi : (if content then s.wire_octets - core.cmp.impls.OrdUsize.min length s.config.stream_segment
        else ok s.wire_octets) = ok i)
      (hlt : core.cmp.impls.OrdUsize.min length s.config.stream_segment < length)
      (first o2 : fictionet_core.byte_stream.octets.Octets B)
      (hp1 : fictionet_core.byte_stream.octets.Octets.part aR cB bytes 0#usize
        (core.cmp.impls.OrdUsize.min length s.config.stream_segment) = ok first)
      (hp2 : fictionet_core.byte_stream.octets.Octets.part aR cB bytes
        (core.cmp.impls.OrdUsize.min length s.config.stream_segment) length = ok o2)
      (ho : out = some (.Write first))
      (hs' : s' = { s with
        front := some (.Octets o2 content), wire_octets := i
        last_activity := if s.server then s.now else s.last_activity })
  | octetsWhole (bytes : fictionet_core.byte_stream.octets.Octets B) (content : Bool)
      (hf : s.front = some (.Octets bytes content))
      (length : Usize) (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (i : Usize) (hi : (if content then s.wire_octets - core.cmp.impls.OrdUsize.min length s.config.stream_segment
        else ok s.wire_octets) = ok i)
      (hge : ¬ core.cmp.impls.OrdUsize.min length s.config.stream_segment < length)
      (o2 : Option (Wire B)) (q : fictionet_core.queue.Queue (Wire B) WIRE)
      (hpop : fictionet_core.queue.Queue.pop s.wire = ok (o2, q))
      (ho : out = some (.Write bytes))
      (hs' : s' = { s with
        wire := q, front := o2, wire_octets := i
        last_activity := if s.server then s.now else s.last_activity })
  | finish (hf : s.front = some .Finish)
      (o2 : Option (Wire B)) (q : fictionet_core.queue.Queue (Wire B) WIRE)
      (hpop : fictionet_core.queue.Queue.pop s.wire = ok (o2, q))
      (ho : out = some .FinishWrite) (hs' : s' = { s with wire := q, front := o2 })
  | close (hf : s.front = some .Close)
      (o2 : Option (Wire B)) (q : fictionet_core.queue.Queue (Wire B) WIRE)
      (hpop : fictionet_core.queue.Queue.pop s.wire = ok (o2, q))
      (ho : out = some .Close) (hs' : s' = { s with wire := q, front := o2 })

/-- Two-way effect lemma for `rules.Http1.give_down`. -/
theorem give_down_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (out : Option (fictionet_interface_byte_stream.Command B)) :
    rules.Http1.give_down aR aM cB hH kK cC s = ok (out, s') ↔
      GiveDownRun aR cB s s' out := by
  unfold rules.Http1.give_down core.option.Option.take
  constructor
  · intro h
    cases hf : s.front with
    | none =>
      rw [hf] at h; ok_simp h; simp only [Prod.mk.injEq] at h
      exact .empty hf h.1.symm h.2.symm
    | some w =>
      rw [hf] at h
      cases w with
      | Octets bytes content =>
        ok_simp h
        obtain ⟨length, hlen, h⟩ := h
        obtain ⟨count, hcnt, h⟩ := h
        have hcnt' : count = core.cmp.impls.OrdUsize.min length s.config.stream_segment :=
          (ok_eq_ok.mp hcnt).symm
        subst hcnt'
        obtain ⟨i, hi, h⟩ := h
        obtain ⟨q, h⟩ := h
        obtain ⟨front, span, hshape, h⟩ := h
        split at hshape
        · ok_simp hshape
          obtain ⟨first, hp1, hshape⟩ := hshape
          obtain ⟨o2, hp2, htuple⟩ := hshape
          simp only [Prod.mk.injEq] at htuple
          rcases htuple with ⟨rfl, rfl, rfl⟩
          cases hserver : s.server <;> (
            simp [hserver, active_eq, Prod.mk.injEq] at h
            exact .octetsSplit bytes content hf length hlen i hi ‹_› first o2 hp1 hp2
              h.1.symm (by simpa [hserver] using h.2.symm))
        · ok_simp hshape
          obtain ⟨o2, hshape⟩ := hshape
          obtain ⟨wire, hpop, htuple⟩ := hshape
          simp only [Prod.mk.injEq] at htuple
          rcases htuple with ⟨rfl, rfl, rfl⟩
          cases hserver : s.server <;> (
            simp [hserver, active_eq, Prod.mk.injEq] at h
            exact .octetsWhole bytes content hf length hlen i hi ‹_› o2 wire hpop
              h.1.symm (by simpa [hserver] using h.2.symm))
      | Finish =>
        ok_simp h
        obtain ⟨o2, h⟩ := h
        obtain ⟨q, hpop, h⟩ := h
        simp only [Prod.mk.injEq] at h
        exact .finish hf o2 q hpop h.1.symm h.2.symm
      | Close =>
        ok_simp h
        obtain ⟨o2, h⟩ := h
        obtain ⟨q, hpop, h⟩ := h
        simp only [Prod.mk.injEq] at h
        exact .close hf o2 q hpop h.1.symm h.2.symm
  · intro h
    cases h with
    | empty hf ho hs' => simp [hf, ho, hs']
    | octetsSplit bytes content hf length hlen i hi hlt first o2 hp1 hp2 ho hs' =>
      have hlt' := hlt; simp at hlt'
      cases hserver : s.server <;>
        simp [hf, hlen, lift, hi, hlt', hp1, hp2, ho, hs', hserver, active_eq]
    | octetsWhole bytes content hf length hlen i hi hge o2 q hpop ho hs' =>
      have hge' := hge; simp at hge'
      have hnot := Nat.not_lt_of_ge hge'
      cases hserver : s.server <;>
        simp [hf, hlen, lift, hi, hnot, hpop, ho, hs', hserver, active_eq]
    | finish hf o2 q hpop ho hs' => simp [hf, hpop, ho, hs']
    | close hf o2 q hpop ho hs' => simp [hf, hpop, ho, hs']

end Http1EngineRuns
