import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_51e90b0fb6958ec4
import Library
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Inv.TopInv.OfFrame

/-! # `Tcp::arrive`, the one place proofs read it

Before a segment that may open a connection, because it asks to or because it may confirm a cookie, the resets owed for its
pair go to the queue (`Tcp::resets_before_answer`). Without room for them it is left alone. The rest is `Tcp::arrive_ready`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv
open fictionet_interface_datagrams (DatagramSharedASliceU8.datagram)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {now : U64}

/-- The segment `bytes` of the record may open a connection of the pair of `ends` at `s`. -/
def MayOpen (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (b : Bl)
    (ends : fictionet_interface_datagrams.DatagramEndpoints) (bytes : Slice U8) : Prop :=
  ∃ protocol d, b = .Upward (.Transport protocol d) ∧ ends = d.endpoints ∧
    DatagramSharedASliceU8.datagram d = ok bytes ∧ Tcp.may_open mem s bytes = ok true

/-- What an arrival runs. -/
inductive Arrives (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) (b : Bl) (t : Tcp M Bf Rn Rw Ow)
    (answer : fictionet_core.layer.Arrival (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))) : Prop
  | plain (run : Tcp.arrive_ready mem s now b = ok (answer, t)) (never : ∀ {ends bytes}, ¬ MayOpen mem s b ends bytes)
  | after {ends bytes mid} (may : MayOpen mem s b ends bytes)
      (before : Tcp.resets_before_answer mem s now ends bytes = ok (true, mid))
      (run : Tcp.arrive_ready mem mid now b = ok (answer, t))
  | left {ends bytes} (may : MayOpen mem s b ends bytes)
      (before : Tcp.resets_before_answer mem s now ends bytes = ok (false, t)) (done : answer = .Done)

theorem takes_arrive_transport_eq (protocol : U8) (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) = (do
      let bytes ← DatagramSharedASliceU8.datagram d
      let may ← Tcp.may_open mem s bytes
      if may then
        let (ready, mid) ← Tcp.resets_before_answer mem s now d.endpoints bytes
        if ready then Tcp.arrive_ready mem mid now (.Upward (.Transport protocol d)) else ok (.Done, mid)
      else Tcp.arrive_ready mem s now (.Upward (.Transport protocol d))) := rfl

theorem arrives_of_takes {b : Bl} {answer} (run : (tcpTakes mem).arrive s now b = ok (answer, t)) :
    Arrives mem s now b t answer := by
  match b with
  | .ProbeDue _ _ | .Upward (.Error _ _) => exact .plain run fun ⟨_, _, is, _⟩ => nomatch is
  | .Upward (.Transport protocol d) =>
    rw [takes_arrive_transport_eq] at run
    obtain ⟨bytes, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨may, opens, run⟩ := Library.bind_ok_inv run
    cases may with
    | false =>
      refine .plain run fun ⟨_, _, is, _, read', opens'⟩ => ?_
      cases is
      cases Library.ok_inj (read.symm.trans read')
      cases Library.ok_inj (opens.symm.trans opens')
    | true =>
      obtain ⟨⟨ready, mid⟩, before, run⟩ := Library.bind_ok_inv run
      cases ready with
      | true => exact .after ⟨protocol, d, rfl, rfl, read, opens⟩ before run
      | false =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .left ⟨protocol, d, rfl, rfl, read, opens⟩ before rfl

/-- Every returning arrival answers `Done`. -/
theorem takes_arrive_answer_done {b : Bl} {answer} (run : (tcpTakes mem).arrive s now b = ok (answer, t)) :
    answer = .Done := by
  cases arrives_of_takes run with
  | plain run | after _ _ run => exact arrive_ready_answer_done mem run
  | left _ _ done => exact done

/-- A record that may open no connection arrives at once. -/
theorem takes_arrive_plain {b : Bl} (plain : ∀ protocol d, b = .Upward (.Transport protocol d) →
      ∃ bytes, DatagramSharedASliceU8.datagram d = ok bytes ∧ Tcp.may_open mem s bytes = ok false) :
    (tcpTakes mem).arrive s now b = Tcp.arrive_ready mem s now b := by
  match b with
  | .ProbeDue _ _ | .Upward (.Error _ _) => rfl
  | .Upward (.Transport protocol d) =>
    obtain ⟨bytes, data, opens⟩ := plain protocol d rfl
    exact (takes_arrive_transport_eq protocol d).trans (by simp only [data, bind_ok, opens, Bool.false_eq_true, ↓reduceIte])

end TcpEffect
