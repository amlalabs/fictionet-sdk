import TcpWork.Explore.Tactic
import TcpWork.Keeps.AssembleRunsAdd
import FictionetLayerTcpCounted.arrive_Conn_ingest_sack_blocks_loop

/-! # `arrive.Conn.ingest_sack_blocks_loop` adds at most one run a block

The loop records each of the `limit - i` blocks left with `Runs.add`, which
adds at most one run. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.ingest_sack_blocks_loop.grows {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (s : conn.Sending) (r : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspect_new : Bool)
    (new_una : Std.U64)
    (limit : Std.Usize) (last : Std.U64) (covered : Bool) (i : Std.Usize) (learned : Bool)
    (out : conn.Sending × assemble.Runs E × Bool × Bool) (c : Nat)
    (h : (arrive.Conn.ingest_sack_blocks_loop i1 i2 s r sack inspect_new new_una limit last covered i
      learned).run = ok (out, c)) :
    out.2.1.len.val ≤ r.len.val + (limit.val - i.val) := by
  suffices H : ∀ (k : Nat) (s : conn.Sending) (r : assemble.Runs E) (covered : Bool)
      (i : Std.Usize) (learned : Bool) (out : conn.Sending × assemble.Runs E × Bool × Bool)
      (c : Nat), limit.val - i.val = k →
      (arrive.Conn.ingest_sack_blocks_loop i1 i2 s r sack inspect_new new_una limit last covered i
        learned).run = ok (out, c) →
      out.2.1.len.val ≤ r.len.val + (limit.val - i.val) from H _ s r covered i learned out c rfl h
  intro k
  induction k with
  | zero =>
    intro s r covered i learned out c hk h
    have hbase : BaseRuns r := trivial
    rw [arrive.Conn.ingest_sack_blocks_loop] at h
    explore_keep h
  | succ k ih =>
    intro s r covered i learned out c hk h
    have hbase : BaseRuns r := trivial
    rw [arrive.Conn.ingest_sack_blocks_loop] at h
    explore_keep h

/-- The scoreboard after the loop, `limit - i` being at most the four blocks
of a segment. -/
theorem arrive.Conn.ingest_sack_blocks_loop.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (s : conn.Sending) (r : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspect_new : Bool)
    (new_una : Std.U64)
    (limit : Std.Usize) (last : Std.U64) (covered : Bool) (i : Std.Usize) (learned : Bool)
    (out : conn.Sending × assemble.Runs E × Bool × Bool) (c : Nat)
    (hl : limit.val - i.val ≤ 4)
    (h : (arrive.Conn.ingest_sack_blocks_loop i1 i2 s r sack inspect_new new_una limit last covered i
      learned).run = ok (out, c)) :
    RunsGrows r out.2.1 4 := by
  have := arrive.Conn.ingest_sack_blocks_loop.grows i1 i2 s r sack inspect_new new_una limit last covered
    i learned out c h
  unfold RunsGrows
  omega

end fictionet_layer_tcp.Counted
