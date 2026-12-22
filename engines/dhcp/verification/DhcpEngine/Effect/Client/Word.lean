import FictionetEngineDhcp.Groups.Client_locate
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_word

/-! # `Client::word`, the one place proofs read it

Form: Run + iff (`WordRun`, `word_effect`).

`word` locates the option `code` (`Client.locate`) and reads it as a
big-endian word (`values.be32`) when it is four octets long, in the
message's payload or in the scratch arena where it was joined. Any other
option gives nothing. `word_effect` states a run as `WordRun`. It is the
only proof that unfolds `Client.word`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::word`: one constructor per outcome. -/
inductive WordRun (c : Client B M V D W S OFFERS OUT) (m : Received B) (code : U8) :
    Option U32 × Client B M V D W S OFFERS OUT → Prop
  | absent {c₁ : Client B M V D W S OFFERS OUT}
      (locate : Client.locate asRef cl inst c m code = ok (.Absent, c₁)) :
      WordRun c m code (none, c₁)
  | no_room {c₁ : Client B M V D W S OFFERS OUT}
      (locate : Client.locate asRef cl inst c m code = ok (.NoRoom, c₁)) :
      WordRun c m code (none, c₁)
  | at_word {pos n : Usize} {s : Slice U8} {w : U32} {c₁ : Client B M V D W S OFFERS OUT}
      (locate : Client.locate asRef cl inst c m code = ok (.At pos n, c₁)) (four : n.val = 4)
      (bytes : asRef.as_ref m.payload = ok s) (be : values.be32 s pos = ok w) :
      WordRun c m code (some w, c₁)
  | at_other {pos n : Usize} {c₁ : Client B M V D W S OFFERS OUT}
      (locate : Client.locate asRef cl inst c m code = ok (.At pos n, c₁)) (other : n.val ≠ 4) :
      WordRun c m code (none, c₁)
  | held_word {n : Usize} {s : Slice U8} {w : U32} {c₁ : Client B M V D W S OFFERS OUT}
      (locate : Client.locate asRef cl inst c m code = ok (.Held n, c₁)) (four : n.val = 4)
      (scratch : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c₁.arenas.scratch = ok s)
      (be : values.be32 s 0#usize = ok w) :
      WordRun c m code (some w, c₁)
  | held_other {n : Usize} {c₁ : Client B M V D W S OFFERS OUT}
      (locate : Client.locate asRef cl inst c m code = ok (.Held n, c₁)) (other : n.val ≠ 4) :
      WordRun c m code (none, c₁)

/-- The effect lemma of `Client::word`. -/
theorem word_effect (c : Client B M V D W S OFFERS OUT) (m : Received B) (code : U8)
    (r : Option U32 × Client B M V D W S OFFERS OUT) :
    Client.word asRef cl inst c m code = ok r ↔ WordRun asRef cl inst c m code r := by
  unfold Client.word
  constructor
  · intro h
    obtain ⟨⟨l, c₁⟩, hl, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    cases l with
    | Absent => rw [← ok_inj h]; exact .absent hl
    | NoRoom => rw [← ok_inj h]; exact .no_room hl
    | At pos n =>
      dsimp only at h
      split at h
      · rename_i hn
        obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
        obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .at_word hl hn hs hw
      · rename_i hn
        rw [← ok_inj h]
        exact .at_other hl hn
    | Held n =>
      dsimp only at h
      split at h
      · rename_i hn
        obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
        obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .held_word hl hn hs hw
      · rename_i hn
        rw [← ok_inj h]
        exact .held_other hl hn
  · intro run
    cases run with
    | absent hl => exact bind_eq_ok.mpr ⟨_, hl, rfl⟩
    | no_room hl => exact bind_eq_ok.mpr ⟨_, hl, rfl⟩
    | at_word hl hn hs hw =>
      refine bind_eq_ok.mpr ⟨_, hl, ?_⟩
      rw [uncurry_apply_pair]
      dsimp only
      split
      · exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hw, rfl⟩⟩
      · rename_i hne; exact absurd hn hne
    | at_other hl hn =>
      refine bind_eq_ok.mpr ⟨_, hl, ?_⟩
      rw [uncurry_apply_pair]
      dsimp only
      split
      · rename_i heq; exact absurd heq hn
      · rfl
    | held_word hl hn hs hw =>
      refine bind_eq_ok.mpr ⟨_, hl, ?_⟩
      rw [uncurry_apply_pair]
      dsimp only
      split
      · exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hw, rfl⟩⟩
      · rename_i hne; exact absurd hn hne
    | held_other hl hn =>
      refine bind_eq_ok.mpr ⟨_, hl, ?_⟩
      rw [uncurry_apply_pair]
      dsimp only
      split
      · rename_i heq; exact absurd heq hn
      · rfl

end DhcpEffect
