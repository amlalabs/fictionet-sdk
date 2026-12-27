import TcpLayer.Lemmas.Handshake.Cookie.Stash.Reads
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Lemmas.Walk

/-! # The header-predicted path with the cookie MTU stash

`take_predicted` and `take_predicted_state_ack` read the host's rows and
write them back; neither reads `cookie_ack_mtu`. So on the host with `m` in
the stash (`stash m s`) each answers what it answers on `s`, with the stash
put on the host it leaves (`take_predicted_stash`,
`take_predicted_state_ack_stash`).

`take_predicted_state_ack_stash` reads the run on `s` as a run of
`TakePredictedStateAckRun` and builds the same run on `stash m s`.
`take_predicted_stash` walks the run on `s` (`h`) and the same call on
`stash m s` (`hg`, generalized to `g`) in step: each bind the run on `s`
answered is rewritten in `hg`, each branch it took is taken in `hg`
(`lock_walk`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

set_option hygiene false in
/-- Walk `h : <do block on s> = ok (o, s')` and `hg : <the block on the stashed
host> = g` in step to their exits, where `g = ok (o, stash m s')`; `step` is
tried first at every point, for the calls the walk must not enter. -/
macro "lock_walk_with " step:tacticSeq : tactic => `(tactic| (
  repeat' (first
    | ($step)
    | ((have hp := Library.ok_pair_inj h; obtain ⟨rfl, rfl⟩ := hp); subst hg; rfl)
    | ((have hp := Library.ok_inj h; subst hp); subst hg; rfl)
    | (with_reducible (have hi := TcpLayerWalk.ite_cases h; clear h; rcases hi with ⟨hc, h⟩ | ⟨hc, h⟩) <;> first | (rw [ite_eq_left hc] at hg) | (rw [ite_eq_right hc] at hg))
    | (with_reducible (have hb := Library.bind_ok_inv h; clear h; obtain ⟨_, he, h⟩ := hb); (rw [he, Aeneas.Std.bind_ok] at hg); split_pairs; (try dsimp only at h hg))
    | (simp only [Aeneas.Std.uncurry_apply_pair] at h hg)
    | ((have hi := TcpLayerWalk.ite_cases h; clear h; rcases hi with ⟨hc, h⟩ | ⟨hc, h⟩) <;> first | (rw [ite_eq_left hc] at hg) | (rw [ite_eq_right hc] at hg))
    | ((have hb := Library.bind_ok_inv h; clear h; obtain ⟨_, he, h⟩ := hb); (rw [he, Aeneas.Std.bind_ok] at hg); split_pairs; (try dsimp only at h hg))
    | ((split at h) <;> (try (rename_i hq; rw [hq] at hg)) <;> (try dsimp only at hg))
    | (dsimp only at h hg))))

/-- `lock_walk_with` with no call left out. -/
macro "lock_walk" : tactic => `(tactic| lock_walk_with fail)

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- **`take_predicted_state_ack` reads past the stash**: on `stash m s` it answers
what it answers on `s`, with the stash put on the host it leaves. -/
theorem take_predicted_state_ack_stash {s s' : Tcp M Bf Rn Rw Ow} (m : U32)
    {at_ : Usize} {bytes : Slice U8} {now : U64} {o : Option Arrived}
    (h : Tcp.take_predicted_state_ack mem s at_ bytes now = ok (o, s')) :
    Tcp.take_predicted_state_ack mem (stash m s) at_ bytes now = ok (o, stash m s') := by
  have host : ∀ (back : Option (conn.Conn Bf Rn) → Rw) (X : conn.Conn Bf Rn),
      TcpEffect.predictedHost (stash m s) back X = stash m (TcpEffect.predictedHost s back X) := by
    intro back X; unfold TcpEffect.predictedHost; split <;> rfl
  refine (TcpEffect.Tcp.take_predicted_state_ack_effect mem _ at_ bytes now _).mpr ?_
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem s at_ bytes now _).mp h with
  | short short => exact .short short
  | no_row long header row_none => exact .no_row long header row_none
  | declined long header row_some rx_ok wake_ok fails =>
    exact .declined long header row_some rx_ok wake_ok fails
  | options_bad long header row_some rx_ok wake_ok t options =>
    exact .options_bad long header row_some rx_ok wake_ok t options
  | ack_outside long header row_some rx_ok wake_ok t options lift outside =>
    exact .ack_outside long header row_some rx_ok wake_ok t options lift outside
  | bad_sum long header row_some rx_ok wake_ok t options lift inside pc_ok total_eq sum_ok
      value_ok bad =>
    exact .bad_sum long header row_some rx_ok wake_ok t options lift inside pc_ok total_eq sum_ok
      value_ok bad
  | taken_go long header row_some rx_ok wake_ok t options lift inside pc_ok total_eq sum_ok
      value_ok opened offered_ok advance_ok window_ok after_ok unsent_ok =>
    rw [← host]
    exact .taken_go long header row_some rx_ok wake_ok t options lift inside pc_ok total_eq sum_ok
      value_ok opened offered_ok advance_ok window_ok after_ok unsent_ok
  | taken_other long header row_some rx_ok wake_ok t options lift inside pc_ok total_eq sum_ok
      value_ok opened offered_ok advance_ok window_ok after_ok not_go =>
    rw [← host]
    exact .taken_other long header row_some rx_ok wake_ok t options lift inside pc_ok total_eq
      sum_ok value_ok opened offered_ok advance_ok window_ok after_ok not_go

/-- **`take_predicted` reads past the stash**: on `stash m s` it answers what it
answers on `s`, with the stash put on the host it leaves. -/
theorem take_predicted_stash {s s' : Tcp M Bf Rn Rw Ow} (m : U32)
    {at_ : Usize} {bytes : Slice U8} {seq_wire ack_wire w3 w4 : U32}
    {data_offset header_len : Usize} {flags : U8} {window : U16} {now : U64} {o : Option Arrived}
    (h : Tcp.take_predicted mem s at_ bytes seq_wire ack_wire w3 w4 data_offset header_len flags
      window now = ok (o, s')) :
    Tcp.take_predicted mem (stash m s) at_ bytes seq_wire ack_wire w3 w4 data_offset header_len
      flags window now = ok (o, stash m s') := by
  generalize hg : Tcp.take_predicted mem (stash m s) at_ bytes seq_wire ack_wire w3 w4 data_offset
    header_len flags window now = g
  rw [TcpEffect.Tcp.take_predicted_eq] at h hg
  dsimp only [stash] at hg
  lock_walk_with (rw [take_predicted_state_ack_stash mem m h] at hg; subst hg; rfl)

end TcpLayerCookieStash
