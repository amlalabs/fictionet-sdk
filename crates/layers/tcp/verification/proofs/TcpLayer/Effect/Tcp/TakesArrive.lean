import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_574c2b8d3bf1093c
import Library
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Inv.TopInv.OfFrame

/-! # `Tcp::arrive`, the one place proofs read it

Before a segment that asks to open a connection, the resets owed for its pair go to the queue
(`Tcp::resets_before_answer`). Without room for them it is left alone. The rest is `Tcp::arrive_ready`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv
open fictionet_interface_datagrams (DatagramSharedASliceU8.datagram)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {now : U64}

/-- The segment `bytes` of the record asks to open a connection of the pair of `ends`. -/
def AsksToOpen (b : Bl) (ends : fictionet_interface_datagrams.DatagramEndpoints) (bytes : Slice U8) : Prop :=
  ∃ protocol d, b = .Upward (.Transport protocol d) ∧ ends = d.endpoints ∧
    DatagramSharedASliceU8.datagram d = ok bytes ∧ asks_to_open bytes = ok true

/-- What an arrival runs. -/
inductive Arrives (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) (b : Bl) (t : Tcp M Bf Rn Rw Ow)
    (answer : fictionet_core.layer.Arrival (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))) : Prop
  | plain (run : Tcp.arrive_ready mem s now b = ok (answer, t))
  | after {ends bytes mid} (asks : AsksToOpen b ends bytes)
      (before : Tcp.resets_before_answer mem s now ends bytes = ok (true, mid))
      (run : Tcp.arrive_ready mem mid now b = ok (answer, t))
  | left {ends bytes} (asks : AsksToOpen b ends bytes)
      (before : Tcp.resets_before_answer mem s now ends bytes = ok (false, t)) (done : answer = .Done)

theorem takes_arrive_transport_eq (protocol : U8) (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) = (do
      let bytes ← DatagramSharedASliceU8.datagram d
      let asks ← asks_to_open bytes
      if asks then
        let (ready, mid) ← Tcp.resets_before_answer mem s now d.endpoints bytes
        if ready then Tcp.arrive_ready mem mid now (.Upward (.Transport protocol d)) else ok (.Done, mid)
      else Tcp.arrive_ready mem s now (.Upward (.Transport protocol d))) := rfl

theorem arrives_of_takes {b : Bl} {answer} (run : (tcpTakes mem).arrive s now b = ok (answer, t)) :
    Arrives mem s now b t answer := by
  match b with
  | .ProbeDue _ _ | .Upward (.Error _ _) => exact .plain run
  | .Upward (.Transport protocol d) =>
    rw [takes_arrive_transport_eq] at run
    obtain ⟨bytes, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨asks, asked, run⟩ := Library.bind_ok_inv run
    cases asks with
    | false => exact .plain run
    | true =>
      obtain ⟨⟨ready, mid⟩, before, run⟩ := Library.bind_ok_inv run
      cases ready with
      | true => exact .after ⟨protocol, d, rfl, rfl, read, asked⟩ before run
      | false =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .left ⟨protocol, d, rfl, rfl, read, asked⟩ before rfl

/-- Every returning arrival answers `Done`. -/
theorem takes_arrive_answer_done {b : Bl} {answer} (run : (tcpTakes mem).arrive s now b = ok (answer, t)) :
    answer = .Done := by
  cases arrives_of_takes run with
  | plain run | after _ _ run => exact arrive_ready_answer_done mem run
  | left _ _ done => exact done

/-- A record that asks to open no connection arrives at once. -/
theorem takes_arrive_plain {b : Bl} (plain : ∀ ends bytes, ¬ AsksToOpen b ends bytes)
    (read : ∀ protocol d, b = .Upward (.Transport protocol d) →
      ∃ bytes asks, DatagramSharedASliceU8.datagram d = ok bytes ∧ asks_to_open bytes = ok asks) :
    (tcpTakes mem).arrive s now b = Tcp.arrive_ready mem s now b := by
  match b with
  | .ProbeDue _ _ | .Upward (.Error _ _) => rfl
  | .Upward (.Transport protocol d) =>
    obtain ⟨bytes, asks, data, asked⟩ := read protocol d rfl
    cases asks with
    | true => exact absurd ⟨protocol, d, rfl, rfl, data, asked⟩ (plain d.endpoints bytes)
    | false =>
      exact (takes_arrive_transport_eq protocol d).trans (by simp only [data, bind_ok, asked, Bool.false_eq_true, ↓reduceIte])

/-- A segment that asks to open one arrives after the resets of its pair, or is left. -/
theorem takes_arrive_opening {b : Bl} {ends bytes} (asks : AsksToOpen b ends bytes) :
    (tcpTakes mem).arrive s now b = (do
      let (ready, mid) ← Tcp.resets_before_answer mem s now ends bytes
      if ready then Tcp.arrive_ready mem mid now b else ok (.Done, mid)) := by
  obtain ⟨protocol, d, rfl, rfl, data, asked⟩ := asks
  exact (takes_arrive_transport_eq protocol d).trans (by simp only [data, bind_ok, asked, ↓reduceIte])

end TcpEffect
