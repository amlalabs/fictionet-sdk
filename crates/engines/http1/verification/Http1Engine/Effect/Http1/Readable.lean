module
public import Http1Engine.Effect.Http1.ReadRoom
import all FictionetEngineHttp1.Groups.rules_Http1_readable
@[expose] public section

/-! # Effect lemma for `rules.Http1.readable` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ReadableEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.readable`. -/
inductive ReadableRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (res : Bool) : Prop where
  | noRoom
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok false)
      (hres : res = false)
  | head
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Head)
      (hmr : rules.Http1.message_ready aR aM cB hH kK cC s = ok res)
  | bodyNoCarry
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (rd : Receiving) (hr : s.read = .Body rd) (hca : s.carry = none)
      (hmr : rules.Http1.message_ready aR aM cB hH kK cC s = ok res)
  | bodyCarry
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (rd : Receiving) (sp : fictionet_codec.parse.Span)
      (hr : s.read = .Body rd) (hca : s.carry = some sp)
      (hres : res = if rd.discard then true else decide (s.user_octets < s.config.user_octets))
  | paused
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Paused)
      (hend : rules.Http1.end_ready aR aM cB hH kK cC s = ok res)
  | discardNoSeg
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Discard) (hseg : s.segment = none)
      (hend : rules.Http1.end_ready aR aM cB hH kK cC s = ok res)
  | discardUnread
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Discard) (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hlt : held.at < len)
      (hres : res = true)
  | discardRel
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Discard) (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hge : ¬ (held.at < len))
      (hrel : rules.Http1.releasable aR aM cB hH kK cC s true = ok res)
  | ended
      (hrr : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Ended)
      (hrel : rules.Http1.releasable aR aM cB hH kK cC s true = ok res)

/-- Exact two-way effect lemma for `rules.Http1.readable`. -/
theorem readable_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (res : Bool) :
    rules.Http1.readable aR aM cB hH kK cC s = ok res ↔
    ReadableRun aR aM cB hH kK cC s res := by
  constructor
  · intro h
    unfold rules.Http1.readable at h
    ok_simp h; obtain ⟨rr, hrr, h⟩ := h
    cases rr with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h; exact .noRoom hrr h.symm
    | true =>
      simp only [↓reduceIte] at h
      cases hr : s.read with
      | Head => rw [hr] at h; exact .head hrr hr h
      | Body rd =>
        rw [hr] at h; dsimp only at h
        cases hca : s.carry with
        | none => rw [hca] at h; exact .bodyNoCarry hrr rd hr hca h
        | some sp =>
          rw [hca] at h; dsimp only at h
          have hres : res = if rd.discard then true else decide (s.user_octets < s.config.user_octets) := by
            cases hdisc : rd.discard <;> rw [hdisc] at h <;> simp at h ⊢ <;> first | exact h | exact h.symm
          exact .bodyCarry hrr rd sp hr hca hres
      | Paused => rw [hr] at h; exact .paused hrr hr h
      | Discard =>
        rw [hr] at h; dsimp only at h
        cases hseg : s.segment with
        | none => rw [hseg] at h; exact .discardNoSeg hrr hr hseg h
        | some held =>
          rw [hseg] at h; dsimp only at h; ok_simp h
          obtain ⟨len, hlen, h⟩ := h
          by_cases hlt : held.at < len
          · simp only [hlt, ↓reduceIte, ok_eq_ok] at h; exact .discardUnread hrr hr held len hseg hlen hlt h.symm
          · simp only [hlt, ↓reduceIte] at h; exact .discardRel hrr hr held len hseg hlen hlt h
      | Ended => rw [hr] at h; exact .ended hrr hr h
  · intro h
    unfold rules.Http1.readable
    cases h with
    | noRoom hrr hres => rw [hrr]; simp [hres]
    | head hrr hr hmr => rw [hrr]; simp only [bind_ok, ↓reduceIte, hr]; exact hmr
    | bodyNoCarry hrr rd hr hca hmr => rw [hrr]; simp only [bind_ok, ↓reduceIte, hr, hca]; exact hmr
    | bodyCarry hrr rd sp hr hca hres =>
      rw [hrr]; simp only [bind_ok, ↓reduceIte, hr, hca]
      cases hdisc : rd.discard <;> simp [hdisc, hres]
    | paused hrr hr hend => rw [hrr]; simp only [bind_ok, ↓reduceIte, hr]; exact hend
    | discardNoSeg hrr hr hseg hend => rw [hrr]; simp only [bind_ok, ↓reduceIte, hr, hseg]; exact hend
    | discardUnread hrr hr held len hseg hlen hlt hres =>
      rw [hrr]; simp only [bind_ok, ↓reduceIte, hr, hseg]; rw [hlen]; simp only [bind_ok, hlt, ↓reduceIte, hres]
    | discardRel hrr hr held len hseg hlen hge hrel =>
      rw [hrr]; simp only [bind_ok, ↓reduceIte, hr, hseg]; rw [hlen]; simp only [bind_ok, hge, ↓reduceIte]
      exact hrel
    | ended hrr hr hrel => rw [hrr]; simp only [bind_ok, ↓reduceIte, hr]; exact hrel

/-- `readable` says yes only when the application queue has room for 6 events. -/
theorem readable_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.readable aR aM cB hH kK cC s = ok true) :
    s.user.len.val + 6 ≤ USER.val := by
  match (readable_iff aR aM cB hH kK cC s true).mp h with
  | .noRoom _ hres => cases hres
  | .head hrr _ _ | .bodyNoCarry hrr .. | .bodyCarry hrr .. | .paused hrr ..
  | .discardNoSeg hrr .. | .discardUnread hrr .. | .discardRel hrr .. | .ended hrr .. =>
    exact read_room_spec aR aM cB hH kK cC s hrr

theorem readable_head_message_ready (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hread : s.read = .Head) (h : rules.Http1.readable aR aM cB hH kK cC s = ok true) :
    rules.Http1.message_ready aR aM cB hH kK cC s = ok true := by
  match (readable_iff aR aM cB hH kK cC s true).mp h with
  | .head _ _ hmr => exact hmr
  | .noRoom _ hres => cases hres
  | .bodyNoCarry _ _ hr .. | .bodyCarry _ _ _ hr .. | .paused _ hr _
  | .discardNoSeg _ hr .. | .discardUnread _ hr .. | .discardRel _ hr .. | .ended _ hr _ =>
    rw [hread] at hr; cases hr

end ReadableEffect

end Http1EngineRuns
