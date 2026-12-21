import FictionetLayerTcpCounted.cookie_Tcp_cookie_of
import TcpWork.Calls.CookieCookieCodecValidate

/-! # The work of `cookie.Tcp.cookie_of`

A completing ACK's cookie checked against the ISN after the SYN and, on a
miss, against the segment's own sequence number (window probe at the IRS): at
most two `validate`s, still within the single-check bound via the 8-byte
stride of `siphash24_loop0`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

private theorem siphash24_loop0_dec8 (message : Slice U8) (full : Usize) :
    ∀ (x y : fictionet_core.siphash.State × Usize) (c : Nat),
      ((fun (p : fictionet_core.siphash.State × Usize) =>
        match p with
        | (state1, at1) => fictionet_core.Counted.siphash.siphash24_loop0.body message full state1 at1)
        x).run = ok (ControlFlow.cont y, c) → (full.val - y.2.val + 7) / 8 < (full.val - x.2.val + 7) / 8 := by
  intro x y c h
  obtain ⟨st, at_⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.siphash.siphash24_loop0.body at h
  run_walk h
  all_goals first
    | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; done)
    | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; bound_prep; scalar_tac)

private theorem siphash24_loop0_tight (message : Slice U8) (state : fictionet_core.siphash.State)
    (full «at» : Usize) :
    Bounded (fictionet_core.Counted.siphash.siphash24_loop0 message state full «at»)
      (((full.val - «at».val + 7) / 8 + 1) * fictionet_core.Counted.siphash.siphash24_loop0.body.cost) := by
  unfold fictionet_core.Counted.siphash.siphash24_loop0
  exact Bounded.loop (fun p => (full.val - p.2.val + 7) / 8)
    (fun ⟨a, b⟩ => fictionet_core.Counted.siphash.siphash24_loop0.body.bounded message full a b)
    (siphash24_loop0_dec8 message full) (state, «at»)

private theorem siphash24_tight (k0 k1 : U64) (message : Slice U8) (h : message.length ≤ 49) :
    Bounded (fictionet_core.Counted.siphash.siphash24 k0 k1 message)
      (1 + fictionet_core.Counted.siphash.init.cost +
        8 * fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
        50 * fictionet_core.Counted.siphash.siphash24_loop1.body.cost +
        fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost) := by
  have hloop0 := siphash24_loop0_tight message
  have hloop1 := fictionet_core.Counted.siphash.siphash24_loop1_rounds_le message
  unfold fictionet_core.Counted.siphash.siphash24
  generalize fictionet_core.Counted.siphash.siphash24_loop0 message = l0 at hloop0 ⊢
  bound_walk
  bound_prep
  all_goals (try simp only [Slice.len_val] at *)
  all_goals scalar_tac

private theorem encode_tight (self : cookie.CookieCodec) (ends : conn.Ends)
    (peer_isn : Std.U32) (epoch : Std.U64) (bucket : Std.U32) :
    Bounded (cookie.CookieCodec.encode self ends peer_isn epoch bucket)
      (60 + fictionet_core.Counted.siphash.fold_key.cost +
        8 * fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
        50 * fictionet_core.Counted.siphash.siphash24_loop1.body.cost +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost) := by
  have sip := siphash24_tight
  have hpre := @array_index_to_len
  have hsl := @lift_to_slice_len
  obtain ⟨network, local_port, remote_port⟩ := ends
  unfold cookie.CookieCodec.encode
  generalize fictionet_core.Counted.siphash.siphash24 = sh at sip ⊢
  bound_done_split

private theorem validate_tight (self : cookie.CookieCodec) (ends : conn.Ends)
    (peer_isn token : Std.U32) (now : Std.U64) :
    Bounded (cookie.CookieCodec.validate self ends peer_isn token now)
      (1 + cookie.MSS_MASK.cost + cookie.mss_table.cost +
        2 * (60 + fictionet_core.Counted.siphash.fold_key.cost +
        8 * fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
        50 * fictionet_core.Counted.siphash.siphash24_loop1.body.cost +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost)) := by
  have enc := encode_tight
  unfold cookie.CookieCodec.validate
  generalize cookie.CookieCodec.encode = ef at enc ⊢
  bound_done

theorem cookie.Tcp.cookie_of.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends)
    (seg : arrive.Seg) (now : Std.U64) :
    Bounded (cookie.Tcp.cookie_of memoryMemoryInst self ends seg now)
      (2 + cookie.MSS_MASK.cost + cookie.mss_table.cost +
        2 * (100 + fictionet_core.Counted.siphash.fold_key.cost +
        50 * (fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
          fictionet_core.Counted.siphash.siphash24_loop1.body.cost) +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost)) := by
  have validate := validate_tight
  unfold cookie.Tcp.cookie_of
  generalize cookie.CookieCodec.validate = vf at validate ⊢
  bound_done

end fictionet_layer_tcp.Counted
