import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_574c2b8d3bf1093c
import TcpLayer.Effect.Tcp.ArriveSlow

/-! # `Tcp::arrive`, the one place proofs read it

`Tcp.takes_arrive_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

private theorem bind_congr_ok {α β : Type _} (x : Result α) (f g : α → Result β)
    (h : ∀ a, x = ok a → f a = g a) :
    Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  cases x with
  | ret a =>
    simp only [bind_ok]
    exact h a rfl
  | vis i k =>
    cases i with
    | fail err =>
      simp only [bind_vis]
      congr 1
      funext e
      cases e
  | div =>
    simp only [bind_div]

/-- `Tcp::arrive` in expanded form after inlining `Tcp::arrive_slow`. -/
theorem Tcp.takes_arrive_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (below : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice Std.U8)) (fictionet_interface_datagrams.Errored (Slice Std.U8))) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive memoryMemoryInst self now below =
      ((do
      match below with
      | fictionet_interface_datagrams.Up.Upward u =>
        match u with
        | fictionet_interface_datagrams.Upward.Transport _ d =>
          let b ←
            fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header d
          let network ←
            if b
            then
              do
              let (source, destination) ←
                fictionet_interface_datagrams.DatagramSharedASliceU8.ipv6_endpoints
                  d
              let i ← destination >>> 120#i32
              if i = 255#u128
              then ok none
              else
                ok (some (fictionet_proto_tcp.segment.Network.V6 source
                  destination))
            else
              do
              let (source, destination) ←
                fictionet_interface_datagrams.DatagramSharedASliceU8.ipv4_endpoints
                  d
              let i ← destination >>> 28#i32
              if (i != 14#u32) && (destination != core.num.U32.MAX)
              then
                ok (some (fictionet_proto_tcp.segment.Network.V4 source
                  destination))
              else ok none
          match network with
          | none =>
            let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
            ok (fictionet_core.layer.Arrival.Done, self1)
          | some network1 =>
            let (lc, b1) ←
              match d.link with
              | fictionet_interface_packets.LinkCast.Unicast =>
                ok (fictionet_interface_packets.LinkCast.Unicast, true)
              | fictionet_interface_packets.LinkCast.Multicast =>
                ok (fictionet_interface_packets.LinkCast.Multicast, false)
              | fictionet_interface_packets.LinkCast.Broadcast =>
                ok (fictionet_interface_packets.LinkCast.Broadcast, false)
            if (¬ d.directed_broadcast) && b1
            then
              let syns ←
                if d.source_directed_broadcast || d.source_anycast
                then ok Syns.Ignored
                else ok Syns.Taken
              let b2 ← ce_of network1 { d with link := lc }
              if b2
              then
                let s ←
                  fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
                    { d with link := lc }
                let (_, self1) ←
                  Tcp.take_with_ce memoryMemoryInst self network1 s syns true now
                ok (fictionet_core.layer.Arrival.Done, self1)
              else
                let s ←
                  fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
                    { d with link := lc }
                let (_, self1) ←
                  Tcp.take memoryMemoryInst self network1 s syns now
                ok (fictionet_core.layer.Arrival.Done, self1)
            else
              let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
              ok (fictionet_core.layer.Arrival.Done, self1)
        | fictionet_interface_datagrams.Upward.Error _ e =>
          let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
          let self2 ← Tcp.report memoryMemoryInst self1 e
          ok (fictionet_core.layer.Arrival.Done, self2)
      | fictionet_interface_datagrams.Up.ProbeDue _ _ =>
        let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
        ok (fictionet_core.layer.Arrival.Done, self1)
      ) : Result ((fictionet_core.layer.Arrival (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError) (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice Std.U8)))) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive Tcp.arrive_with_mtu
  simp only [Tcp.take_with_mtu, ↓reduceIte, Tcp.take_with_ce, Bool.false_eq_true]
  cases below with
  | ProbeDue _ _ =>
    simp only [Tcp.arrive_slow_eq]
  | Upward u =>
    cases u with
    | Error _ _ =>
      simp only [Tcp.arrive_slow_eq]
    | Transport _ d =>
      dsimp only
      have heta : ∀ (lc : fictionet_interface_packets.LinkCast) (db : Bool),
          d.link = lc → d.directed_broadcast = db →
          ({ packet := d.packet, start := d.start, «end» := d.end, specific := d.specific,
             link := lc, reply_allowed := d.reply_allowed, directed_broadcast := db,
             source_directed_broadcast := d.source_directed_broadcast,
             from_outside := d.from_outside, source_anycast := d.source_anycast } :
              fictionet_interface_datagrams.Datagram (Slice Std.U8)) = d := by
        rintro lc db rfl rfl; cases d; rfl
      refine bind_congr_ok _ _ _ fun b hok => ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlink : d.link with
        | Multicast =>
          have hrec := heta _ d.directed_broadcast hlink rfl
          simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            hrec]
          rw [Tcp.arrive_slow_eq]
          simp only [hok, bind_ok, Bool.false_eq_true, ↓reduceIte, hlink, uncurry_apply_pair,
            Bool.and_false]
          rfl
        | Broadcast =>
          have hrec := heta _ d.directed_broadcast hlink rfl
          simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            hrec]
          rw [Tcp.arrive_slow_eq]
          simp only [hok, bind_ok, Bool.false_eq_true, ↓reduceIte, hlink, uncurry_apply_pair,
            Bool.and_false]
          rfl
        | Unicast =>
          cases hdir : d.directed_broadcast with
          | true =>
            have hrec := heta .Unicast true hlink hdir
            simp only [bind_ok, uncurry_apply_pair, not_false_eq_true, decide_true,
              not_true_eq_false, decide_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hrec]
            rw [Tcp.arrive_slow_eq]
            simp only [hok, bind_ok, Bool.false_eq_true, ↓reduceIte, hlink, uncurry_apply_pair,
              hdir, not_true_eq_false, decide_false, Bool.false_and]
            rfl
          | false =>
            have hdu := heta .Unicast false hlink hdir
            simp only [bind_ok, uncurry_apply_pair, not_false_eq_true, decide_true, Bool.true_and,
              hdu, Std.bind_assoc]
            refine bind_congr_ok _ _ _ fun sd h4ok => ?_
            obtain ⟨src, dst⟩ := sd
            simp only [uncurry_apply_pair, Std.bind_assoc]
            refine bind_congr_ok _ _ _ fun i hsok => ?_
            by_cases hc : ((i != 14#u32) && (dst != core.num.U32.MAX)) = true
            · simp only [hc, ↓reduceIte, bind_ok]
              cases hsyns : (d.source_directed_broadcast || d.source_anycast) with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
                refine bind_congr_ok _ _ _ fun ce hceok => ?_
                cases ce with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                | true =>
                  simp only [↓reduceIte]
                  rw [Tcp.arrive_slow_eq]
                  simp only [hok, bind_ok, Bool.false_eq_true, ↓reduceIte, h4ok, hsok, hc, hlink,
                    uncurry_apply_pair, hdir, not_false_eq_true, decide_true, Bool.true_and, hsyns,
                    hdu, hceok]
                  rfl
              | true =>
                simp only [↓reduceIte, bind_ok]
                refine bind_congr_ok _ _ _ fun ce hceok => ?_
                cases ce with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                | true =>
                  simp only [↓reduceIte]
                  rw [Tcp.arrive_slow_eq]
                  simp only [hok, bind_ok, Bool.false_eq_true, ↓reduceIte, h4ok, hsok, hc, hlink,
                    uncurry_apply_pair, hdir, not_false_eq_true, decide_true, Bool.true_and, hsyns,
                    hdu, hceok]
                  rfl
            · have hcf : ((i != 14#u32) && (dst != core.num.U32.MAX)) = false :=
                Bool.eq_false_of_not_eq_true hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, bind_ok]
              rw [Tcp.arrive_slow_eq]
              simp only [hok, bind_ok, Bool.false_eq_true, ↓reduceIte, h4ok, uncurry_apply_pair,
                hsok, hcf]
      · simp only [↓reduceIte]
        cases hlink : d.link
        all_goals
          have hrec := heta _ d.directed_broadcast hlink rfl
          simp only [bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hrec]
          rw [Tcp.arrive_slow_eq]
          simp only [hok, bind_ok, ↓reduceIte, hlink, uncurry_apply_pair, hrec]
          refine bind_congr_ok _ _ _ fun net _ => ?_
          cases net with
          | none => rfl
          | some net =>
            dsimp only
            split
            · rename_i allowed
              rw [if_pos allowed]
              refine bind_congr_ok _ _ _ fun syns _ => ?_
              refine bind_congr_ok _ _ _ fun ce _ => ?_
              cases ce <;> rfl
            · rename_i denied
              rw [if_neg denied]

end TcpEffect
