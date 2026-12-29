import TcpLayer.Lemmas.NoHangs.Fixed.General
import TcpLayer.Lemmas.NoHangs.Fixed.Predicted
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.RowKept.Icmp.HardIcmpClose
import TcpLayer.Effect.RowKept.Icmp.IcmpErrorWithQuote

/-! # `arrive` keeps the arena counts

The trait's `arrive` steps the clock, then gives a transport datagram to
`take_with_ce` or `take` and an ICMP error to `report`. `take` tries the
header-predicted path on the row the flow table names (`take_predicted`), else
scans (`take_unfiled`, which files the flow), else takes the general path
(`take_general_looked`). `report` writes back the row it reads; `file` writes
the flow table alone. Each keeps `HostKept`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

/-- `file` writes the flow table alone. -/
theorem file_kept {s s' : Tcp M Bf Rn Rw Ow} {at' bucket : Usize}
    (h : Tcp.file mem s at' bucket = ok s') (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpEffect.file_flows_of_run mem s at' bucket h]
  exact hq.of_frame (.refl _)

theorem report_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {e : fictionet_interface_datagrams.Errored (Slice U8)}
    (h : Tcp.report mem s e = ok s') (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.report_eq] at h
  host_walk

theorem take_unfiled_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {now : U64}
    {a : Arrived} (h : Tcp.take_unfiled mem s n bytes syns now = ok (a, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.take_unfiled_eq] at h
  host_walk_with with_reducible (first
    | exact take_general_looked_kept laws h hq
    | (have hb := Library.bind_ok_inv h; obtain ⟨_, hb, h⟩ := hb; split_pairs
       first
       | have hq := take_predicted_kept laws hb hq
       | have hq := file_kept hb hq))

theorem take_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {now : U64}
    {a : Arrived} (h : Tcp.take mem s n bytes syns now = ok (a, s')) (hq : HostKept mem s₁ s) :
    HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.take_eq] at h
  host_walk_with with_reducible (first
    | exact take_general_looked_kept laws h hq
    | exact take_unfiled_kept laws h hq
    | (have hb := Library.bind_ok_inv h; obtain ⟨_, hb, h⟩ := hb; split_pairs
       first
       | have hq := step_clock_kept hb hq
       | have hq := take_predicted_kept laws hb hq))

theorem take_with_ce_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {a : Arrived} (h : Tcp.take_with_ce mem s n bytes syns ce now = ok (a, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at h
  split at h
  · exact take_general_kept laws h hq
  · exact take_kept laws h hq

/-- `take_cookie_ack` keeps the arena counts: it takes the segment through
`take_with_ce`, the general path at the MTU, or `take` with the MTU stashed in
`cookie_ack_mtu`, which no count reads. -/
theorem take_cookie_ack_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {a : Arrived}
    (h : Tcp.take_cookie_ack mem s n bytes syns ce now mtu = ok (a, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.take_cookie_ack_eq] at h
  split at h
  · exact take_with_ce_kept laws h hq
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · exact take_with_ce_kept laws h hq
    · split at h
      · exact take_general_with_mtu_kept laws h hq
      · obtain ⟨⟨_, s1⟩, taken, h⟩ := Library.bind_ok_inv h
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact (take_kept laws taken (hq.of_frame (.refl _))).of_frame (.refl _)

/-- `take_with_mtu` keeps the arena counts, whatever route it takes. -/
theorem take_with_mtu_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {a : Arrived}
    (h : Tcp.take_with_mtu mem s n bytes syns ce now mtu = ok (a, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.take_with_mtu_eq] at h
  split at h
  · exact take_with_ce_kept laws h hq
  · try dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · split at h
        · exact take_with_ce_kept laws h hq
        · exact take_cookie_ack_kept laws h hq
      · exact take_general_with_mtu_kept laws h hq
    · exact take_general_with_mtu_kept laws h hq

/-- The arrival once the resets of its pair are on their way keeps the arena counts. -/
private theorem arrive_ready_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {a : fictionet_core.layer.Arrival
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))}
    (h : Tcp.arrive_ready mem s now b = ok (a, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.arrive_ready_eq, TcpEffect.Tcp.arrive_slow_eq] at h
  host_walk_with with_reducible
    (have hb := Library.bind_ok_inv h; obtain ⟨_, hb, h⟩ := hb; split_pairs
     first
     | have hq := step_clock_kept hb hq
     | have hq := report_kept laws hb hq
     | have hq := take_with_mtu_kept laws hb hq)

/-- The resets of a pair before the answer to its SYN keep the arena counts. -/
theorem resets_before_answer_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {ends ready} {bytes}
    (run : Tcp.resets_before_answer mem s now ends bytes = ok (ready, s')) (start : HostKept mem s₁ s) :
    HostKept mem s₁ s' :=
  TcpEffect.resets_before_answer_keeps start (fun kept step => step_clock_kept step kept)
    (fun kept tick => tick_row_for_take_kept laws tick kept)
    (fun kept flush => flush_resets_first_kept laws flush kept) run

/-- **The trait's `arrive` keeps the arena counts.** -/
theorem arrive_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {b : Bl} {a}
    (run : (tcpTakes mem).arrive s now b = ok (a, s')) (start : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  cases TcpEffect.arrives_of_takes run with
  | plain run => exact arrive_ready_kept laws run start
  | after _ before run => exact arrive_ready_kept laws run (resets_before_answer_kept laws before start)
  | left _ before => exact resets_before_answer_kept laws before start

end TcpLayerNoHangs
