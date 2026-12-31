import TcpLayer.Lemmas.Handshake.SynSent.MmsSAtOpen
import TcpLayer.Top.Calls.SynHeldBack
import TcpLayer.Top.Join.SynOnRecord

/-! # The size of a segment over IPv4 that TCP lost for its size

`TcpRel.lost_size`: it is no longer than the device takes, and it fits the limit that IP's refusal names, unless that is one no
device of TCP's has: under 28 octets of text and the header. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopTimersRowUnsentCond

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem TcpRel.lost_size (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm limit : Nat}
    {pair : Lookup.Pair Address} {a : BitVec 32} (four : pair.remoteSocket.address = .v4 a) {tx : Tx} {more : SendMore}
    {e : CallsEv Msg} (here : e ∈ project l)
    (lost : e = .unsentSeg nm pair tx more (.tooLarge limit) true ∨ ∃ t, e = .pathLimited nm pair t limit tx more true) :
    (limit < 48 ∨ tx.bytes.length ≤ limit) ∧ tx.bytes.length ≤ tcpDeviceMms .v4 deviceMtu.val := by
  obtain ⟨-, _, inv, -, _, -, -, -, -, due, -⟩ := rel
  obtain ⟨_, reads, -⟩ := inv.witness
  obtain ⟨fits, plain⟩ : (limit < 48 ∨ tx.bytes.length ≤ limit) ∧ PlainTx tx := by
    rcases lost with rfl | ⟨_, rfl⟩
    · exact ⟨(due _ here).2.1 _ rfl, (due _ here).2.2⟩
    · exact ⟨.inr (due _ here).1, (due _ here).2⟩
  refine ⟨fits, ?_⟩
  have entry : .conn nm ⟨some pair, none, .entry (.sent tx more)⟩ ∈ toHostLog (project l) :=
    toHostLog_mem here (by rcases lost with rfl | ⟨_, rfl⟩ <;> simp [toHostLog])
  obtain ⟨_, net, _, before, is, on, ok, -⟩ := sent_ok_between reads entry rfl
  cases is
  obtain ⟨_, _, rfl⟩ : ∃ source to_, net = .ipv4 source to_ := by
    unfold network at on
    split at on <;> cases on
    · exact ⟨_, _, rfl⟩
    · simp_all
  have fits := ok.2.2.2.2.1
  simp only [mmsSFor, plain.probes] at fits
  have := TcpLayerTopHandshakeSynSentMms.pathLimit_le_initial
    ((tcpLocalConfigOf ((config.after l).receive_bytes nm) deviceMtu key).pathVersion .v4) before
  exact (Nat.le_add_right _ _).trans (fits.trans this)

end TcpTop
