import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows
import StackProofs.Top.Glue.PollUdpRetainedBundleState
import UdpLayer.Effect.Arrive
import UdpLayer.Effect.SocketReceivePort
import UdpLayer.Inv.SendQueues

/-! Empty-tx shadow `Sim` construction and `SameNonTxRows` commutation for all
non-transmit UDP operations (`arrive`, `Query`, `Close`, `Receive`,
`EndBootstrap`, `Bind`, `PermitBootstrap`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedShadowSim

variable {UM U P Rows Addr : Type}

private abbrev uRowsSh (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `RetainedSendOf` is invariant under arbitrary changes to the host's receive
port and bootstrap port lists (`SameWireSendFacts` depends only on wire limits). -/
theorem RetainedSendOf.with_ports_boots {c : Cfg}
    {ports₁ boots₁ ports₂ boots₂ : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports₁ boots₁ pay m ps) :
    RetainedSendOf c ports₂ boots₂ pay m ps := by
  obtain ⟨fAcc, out, hw, hAl, hWire⟩ := h.accepted.accepted
  exact ⟨h.outbound, h.destination, h.dst_port, h.data, h.no_options, h.reported,
    h.fits, h.ended, h.sameFamily,
    ⟨h.accepted.reported,
     ⟨fAcc, out, hw, hAl, hWire.trans (sameWireSendFacts_of_sendFactsOf c c ports₁ boots₁ ports₂ boots₂ ps.request)⟩,
     h.accepted.origin⟩⟩

/-- Equality of every non-transmit field of two sockets. -/
structure NonTxEq (s1 s2 : Socket U P) : Prop where
  port : s1.port = s2.port
  address : s1.address = s2.address
  remote : s1.remote = s2.remote
  rx : s1.rx = s2.rx
  deferred : s1.deferred = s2.deferred
  bootstrap : s1.bootstrap = s2.bootstrap
  wait_v6 : s1.wait_v6 = s2.wait_v6
  checked4 : s1.checked4 = s2.checked4
  checked6 : s1.checked6 = s2.checked6

theorem NonTxEq.refl (s : Socket U P) : NonTxEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem NonTxEq.symm {s1 s2 : Socket U P} (h : NonTxEq s1 s2) : NonTxEq s2 s1 :=
  ⟨h.port.symm, h.address.symm, h.remote.symm, h.rx.symm, h.deferred.symm,
   h.bootstrap.symm, h.wait_v6.symm, h.checked4.symm, h.checked6.symm⟩

theorem NonTxEq.trans {s1 s2 s3 : Socket U P} (h1 : NonTxEq s1 s2) (h2 : NonTxEq s2 s3) : NonTxEq s1 s3 :=
  ⟨h1.port.trans h2.port, h1.address.trans h2.address, h1.remote.trans h2.remote, h1.rx.trans h2.rx,
   h1.deferred.trans h2.deferred, h1.bootstrap.trans h2.bootstrap, h1.wait_v6.trans h2.wait_v6,
   h1.checked4.trans h2.checked4, h1.checked6.trans h2.checked6⟩

theorem NonTxEq.portOfSock_eq {s1 s2 : Socket U P} (h : NonTxEq s1 s2) :
    portOfSock s1 = portOfSock s2 := by
  simp [portOfSock, h.port, h.address, h.remote]

theorem NonTxEq.receive_port_eq {mem : memory.Memory UM U P Rows Addr}
    {s1 s2 : Socket U P} (h : NonTxEq s1 s2) :
    Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s1 =
    Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s2 := by
  rw [UdpEffect.socket_receive_port_eq, UdpEffect.socket_receive_port_eq, h.port, h.address, h.remote]

/-- Pointwise non-transmit agreement between two socket row tables of length `n`. -/
structure SameNonTxRows (mem : memory.Memory UM U P Rows Addr) (n : Usize) (r1 r2 : Rows) : Prop where
  count1 : (uRowsSh mem).count r1 = ok n
  count2 : (uRowsSh mem).count r2 = ok n
  none_iff : ∀ i, i.val < n.val → ((uRowsSh mem).row r1 i = ok none ↔ (uRowsSh mem).row r2 i = ok none)
  some_eq : ∀ i s1 s2, i.val < n.val →
    (uRowsSh mem).row r1 i = ok (some s1) → (uRowsSh mem).row r2 i = ok (some s2) → NonTxEq s1 s2

theorem SameNonTxRows.refl {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r : Rows}
    (hc : (uRowsSh mem).count r = ok n) : SameNonTxRows mem n r r :=
  ⟨hc, hc, fun _ _ => Iff.rfl, fun _ _ _ _ h1 h2 => by
    obtain rfl := Option.some.inj (Library.ok_inj (h1.symm.trans h2)); exact NonTxEq.refl _⟩

theorem SameNonTxRows.symm {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r1 r2 : Rows}
    (h : SameNonTxRows mem n r1 r2) : SameNonTxRows mem n r2 r1 :=
  ⟨h.count2, h.count1, fun i hi => (h.none_iff i hi).symm,
   fun i s2 s1 hi h2 h1 => (h.some_eq i s1 s2 hi h1 h2).symm⟩

theorem SameNonTxRows.row_some_of_left {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r1 r2 : Rows}
    (rows : RowsOk (uRowsSh mem)) (h : SameNonTxRows mem n r1 r2) {i : Usize} {s1 : Socket U P}
    (hi : i.val < n.val) (h1 : (uRowsSh mem).row r1 i = ok (some s1)) :
    ∃ s2, (uRowsSh mem).row r2 i = ok (some s2) ∧ NonTxEq s1 s2 := by
  obtain ⟨o, _, acc⟩ := rows.law.agree r2 i
  cases o with
  | none =>
    have hN1 := (h.none_iff i hi).mpr acc.row
    rw [h1] at hN1; cases Library.ok_inj hN1
  | some s2 => exact ⟨s2, acc.row, h.some_eq i s1 s2 hi h1 acc.row⟩

theorem SameNonTxRows.row_some_of_right {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r1 r2 : Rows}
    (rows : RowsOk (uRowsSh mem)) (h : SameNonTxRows mem n r1 r2) {i : Usize} {s2 : Socket U P}
    (hi : i.val < n.val) (h2 : (uRowsSh mem).row r2 i = ok (some s2)) :
    ∃ s1, (uRowsSh mem).row r1 i = ok (some s1) ∧ NonTxEq s1 s2 := by
  obtain ⟨s1, h1, heq⟩ := h.symm.row_some_of_left rows hi h2
  exact ⟨s1, h1, heq.symm⟩

theorem find_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSh mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2)
    (port : U16) (sp : Option fictionet_core.addresses.Address)
    (src : fictionet_core.addresses.Address) (sport : U16) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.find_loop mem r1 port sp src sport n at_ =
      Udp.find_loop mem r2 port sp src sport n at_ := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.find_loop, Udp.find_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.find_loop, Udp.find_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]
      exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.address, heq.remote, heq.port]
      have sameRest := ih at1 (by omega) (by omega)
      simp only [hat1, bind_ok, sameRest]

theorem find_acquiring_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSh mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (port : U16) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.find_acquiring_loop mem r1 port n at_ =
      Udp.find_acquiring_loop mem r2 port n at_ := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.find_acquiring_loop, Udp.find_acquiring_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.find_acquiring_loop, Udp.find_acquiring_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]
      exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.bootstrap, heq.port]
      cases s2.bootstrap <;> simp only [bind_ok]
      · by_cases hit : (((s2.port = port) && (port != 0#u16)) && false) = true
        · simp [hit]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok]
          exact ih at1 (by omega) (by omega)
      · by_cases hit : (((s2.port = port) && (port != 0#u16)) && true) = true
        · simp [hit]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok]
          exact ih at1 (by omega) (by omega)

theorem sender_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSh mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2)
    (port : U16) (src dst : fictionet_core.addresses.Address) (dport : U16) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.sender_loop mem r1 port src dst dport n at_ =
      Udp.sender_loop mem r2 port src dst dport n at_ := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.sender_loop, Udp.sender_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.sender_loop, Udp.sender_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]
      exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.address, heq.remote, heq.port]
      have sameRest := ih at1 (by omega) (by omega)
      simp only [hat1, bind_ok, sameRest]

end RetainedShadowSim

#print axioms RetainedSendOf.with_ports_boots
#print axioms find_loop_sameNonTx
#print axioms find_acquiring_loop_sameNonTx
#print axioms sender_loop_sameNonTx
end StackGlue.Poll
