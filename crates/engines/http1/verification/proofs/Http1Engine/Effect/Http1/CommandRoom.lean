module
public import Http1Engine.Effect.Http1.Room
public import Http1Engine.Effect.Rules.Full
import all FictionetEngineHttp1.Groups.rules_HEAD_EVENTS
@[expose] public section

/-! # Effect lemma for `rules.Http1.command_room` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure client-ready fullness test in `rules.Http1.command_room`. -/
def commandRoomBlocked (full server : Bool) (w : Write) : Bool :=
  if full then
    if server then false
    else match w with | .Ready => true | .Body _ => false | .Ended => false
  else false

/-- Exact run relation of `rules.Http1.command_room`. -/
inductive CommandRoomRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) : Prop where
  | noRoom (i : Usize) (hi : rules.RULE_WRITES + rules.READ_WRITES = ok i)
      (hroom : rules.Http1.room aR aM cB hH kK cC s rules.HEAD_EVENTS i = ok false)
      (hb : b = false)
  | wireOver (i : Usize) (hi : rules.RULE_WRITES + rules.READ_WRITES = ok i)
      (hroom : rules.Http1.room aR aM cB hH kK cC s rules.HEAD_EVENTS i = ok true)
      (hover : s.wire_octets > s.config.transport_octets) (hb : b = false)
  | pieceShort (i : Usize) (hi : rules.RULE_WRITES + rules.READ_WRITES = ok i)
      (hroom : rules.Http1.room aR aM cB hH kK cC s rules.HEAD_EVENTS i = ok true)
      (hnover : ¬ s.wire_octets > s.config.transport_octets)
      (i1 : Usize) (hi1 : s.config.transport_octets - s.wire_octets = ok i1)
      (hlt : i1 < s.config.piece) (hb : b = false)
  | checked (i : Usize) (hi : rules.RULE_WRITES + rules.READ_WRITES = ok i)
      (hroom : rules.Http1.room aR aM cB hH kK cC s rules.HEAD_EVENTS i = ok true)
      (hnover : ¬ s.wire_octets > s.config.transport_octets)
      (i1 : Usize) (hi1 : s.config.transport_octets - s.wire_octets = ok i1)
      (hge : ¬ i1 < s.config.piece)
      (full : Bool) (hfull : connection.Rules.full s.rules = ok full)
      (hb : b = !commandRoomBlocked full s.server s.write)

/-- Two-way effect lemma for `rules.Http1.command_room`. -/
theorem command_room_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) :
    rules.Http1.command_room aR aM cB hH kK cC s = ok b ↔
      CommandRoomRun aR aM cB hH kK cC s b := by
  unfold rules.Http1.command_room
  constructor
  · intro h
    ok_simp h
    refine h.elim fun i room => ?_
    obtain ⟨hi, br, hbr, h⟩ := room
    split at h
    · rename_i hbt; subst hbt
      split at h
      · exact .wireOver i hi hbr ‹_› (ok_eq_ok.mp h).symm
      · ok_simp h
        obtain ⟨i1, hi1, h⟩ := h
        split at h
        · exact .pieceShort i hi hbr ‹_› i1 hi1 ‹_› (ok_eq_ok.mp h).symm
        · ok_simp h
          refine h.elim fun full blocked => ?_
          obtain ⟨hfull, b1, hb1, hb⟩ := blocked
          have hblk : b1 = commandRoomBlocked full s.server s.write := by
            unfold commandRoomBlocked
            cases full <;> cases hs : s.server <;> cases hw : s.write <;>
              (simp only [hs, hw, ↓reduceIte, Bool.false_eq_true, ok_eq_ok] at hb1; exact hb1.symm)
          subst hblk
          have hbe : b = !commandRoomBlocked full s.server s.write := by
            cases hcb : commandRoomBlocked full s.server s.write with
            | true => rw [hcb] at hb; simpa using hb.symm
            | false => rw [hcb] at hb; simpa using hb.symm
          exact .checked i hi hbr ‹_› i1 hi1 ‹_› full hfull hbe
    · rename_i hbf
      have hbf' : br = false := by simpa using hbf
      subst hbf'
      exact .noRoom i hi hbr (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | noRoom i hi hroom hb => rw [hi]; simp only [bind_ok]; rw [hroom]; simp [hb]
    | wireOver i hi hroom hover hb =>
      rw [hi]; simp only [bind_ok]; rw [hroom]; simp only [bind_ok, ↓reduceIte, hover, hb]
    | pieceShort i hi hroom hnover i1 hi1 hlt hb =>
      rw [hi]; simp only [bind_ok]; rw [hroom]; simp only [bind_ok, ↓reduceIte, hnover]
      rw [hi1]; simp only [bind_ok, hlt, ↓reduceIte, hb]
    | checked i hi hroom hnover i1 hi1 hge full hfull hb =>
      rw [hi]; simp only [bind_ok]; rw [hroom]; simp only [bind_ok, ↓reduceIte, hnover]
      rw [hi1]; simp only [bind_ok, hge, ↓reduceIte]
      rw [hfull]; simp only [bind_ok]
      cases full <;> cases hs : s.server <;> cases hw : s.write <;> simp [commandRoomBlocked, hs, hw, hb]

end Http1EngineRuns
