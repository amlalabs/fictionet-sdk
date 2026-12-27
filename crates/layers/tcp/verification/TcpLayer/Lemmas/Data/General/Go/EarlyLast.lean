import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.EarlyLast
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Sack.Newest.Open
import TcpLayer.Lemmas.Scoreboard

/-! # `RowMatchesInc.early_last_newest` after a receive that takes text (`TcpLayerTopDataGeneralGoEarlyLast`)

A processed arrival on a row that takes text, followed by reaction events that are no arrivals:
the newest octets of the log (`newestOctet`) are those of the arrival when it did not advance
the Acknowledgment Number (`newestOctet_snoc_open`), and `arrive_text` held each of them in the
run at `early_last` (`arrive_text_early_last`). An arrival that consumed the peer's FIN names
no newest octet (`earlyLastNewest_of_finConsumed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoEarlyLast

open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerSackInv (RunsInv)

/-- **The first-SACK-block clause after the text stage** (RFC 2018 section 4): the row `c'`
after `arrive_text` (from `c5`, which keeps `c`'s receive side) and a tail that keeps the run
table and `early_last` holds the run of every newest octet at `early_last`, against the log
`p`, the arrival `x` and reaction events `ps` that are no arrivals. -/
theorem earlyLastNewest_of_text {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c5 c6 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {inc' : Inc Msg} {a : Agreed} {p ps : List Event} {x : Rx} {rs : ReceiveState}
    (h6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6)
    (krecv : c5.recv = c.recv) (kbuf : c5.recv_buffer = c.recv_buffer) (kearly : c5.early = c.early)
    (kfin : c5.recv_cold.early_fin = c.recv_cold.early_fin)
    (htakes : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2)
    (hrfin : c.recv.fin = false)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hwfB : RingWf lwB c.recv_buffer)
    (hearly : RunsInv lwE c.early c.recv.next.val (min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val) (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val) (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hrxn : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrxw : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hpeer : (peerSyn p).isSome = true)
    (hrs : receiveState a p = some rs) (hrsfin : rs.fin = keptPeerFin c)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat c.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat c.recv.next.val) (c.recv.edge.val - c.recv.next.val) y = true)
    (hproto : inc'.proto = p ++ [.received x] ++ ps) (hagreed : inc'.agreed = a)
    (hps : ∀ e ∈ ps, e.rx? = none)
    (hframe_early : c'.early = c6.early)
    (hframe_last : c'.recv_cold.early_last = c6.recv_cold.early_last)
    (hframe_kept : keptPeerFin c' = keptPeerFin c6)
    (hxq : x.d.queued = TcpLayerTopDataRunsMem.boardSeqs
      (TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len) ++ (keptPeerFin c').toList) :
    EarlyLastNewest lwE c' inc' := by
  intro _ hlen y hy _
  rw [hproto, hagreed, TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _ hps] at hy
  have hhi : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
        c.recv.edge.val := by omega
  rw [hhi] at hearly
  have hbind : (receiveState a p).bind (·.fin) = keptPeerFin c := by
    rw [hrs, Option.bind_some, hrsfin]
  have hfin : (receiveState a p).bind (·.fin) = none ∨
      ((receiveState a p).bind (·.fin) = some (UInt32.ofNat c.recv_cold.early_fin.val) ∧
        c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
        c.recv_cold.early_fin.val < c.recv.edge.val) := by
    rw [hbind]
    unfold keptPeerFin
    split
    · rename_i hk
      exact Or.inr ⟨rfl, hk.2.1, hk.2.2⟩
    · exact Or.inl rfl
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [← hseg.text]; have := hseg.text_le; omega
  obtain ⟨hpast, q, hq1, hq2, hq3, hq4, rfl, hyq⟩ :=
    TcpLayerTopSackNewest.newestOctet_snoc_open a p x c.recv.next.val c.recv.edge.val
      c.recv_cold.early_fin.val hpeer hsyn hrxn hrxw hnext_lo hnext_le hspan hdlen hsa hfin y hy
  rw [hseg.seq_toNat] at hpast hq1 hq2
  rw [← hseg.text] at hq2
  have hn5 : c5.recv.next = c.recv.next := by rw [krecv]
  have he5 : c5.recv.edge = c.recv.edge := by rw [krecv]
  have hflags : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have hq_fin : c5.recv.next.val ≤ c5.recv_cold.early_fin.val → q < c5.recv_cold.early_fin.val := by
    rw [hn5, kfin]
    intro hk
    by_cases hlt : c.recv_cold.early_fin.val < c.recv.edge.val
    · apply hq4
      rw [hbind]
      unfold keptPeerFin
      rw [ite_eq_left ⟨hrfin, hk, hlt⟩]
    · omega
  rw [hxq, hframe_early, hframe_kept] at hyq
  obtain ⟨hidx, run, hrun, hs, he⟩ :=
    TcpLayerTopArriveEarlyLast.arrive_text_early_last iR iM eR eM lwB lwE h6 htakes hflags (by rw [kbuf]; exact hwfB)
      (by rw [kearly, hn5, he5]; exact hearly) (by rw [he5, hn5, kbuf]; exact hroom)
      (by rw [hn5, he5]; exact hnext_le) (by rw [he5]; exact hedge) (by rw [he5, hn5]; exact hspan) q
      (by rw [hn5]; exact hpast) (by rw [hn5]; exact hq1) (by rw [hn5]; exact hq2)
      (by rw [he5]; exact hq3) hq_fin hyq (by rw [← hframe_early]; exact hlen)
  rw [hframe_early, hframe_last]
  exact ⟨hidx, run, hrun, q, hs, he, rfl⟩


/-- **The first-SACK-block clause after the peer's FIN is consumed**: an arrival on a row with
the peer's FIN pending, whose held runs and kept FIN lie past RCV.NXT and below RCV.EDGE, that
leaves the receive state with the FIN consumed names no newest octet, whatever the row after. -/
theorem earlyLastNewest_of_finConsumed {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) {c c' : conn.Conn B E}
    {inc' : Inc Msg} {a : Agreed} {p ps : List Event} {x : Rx} {rs : ReceiveState}
    (hpeer : (peerSyn p).isSome = true) (hsyn : x.seg.header.flags.syn = false)
    (hrxn : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrxw : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val) (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hdlen : x.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat c.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat c.recv.next.val) (c.recv.edge.val - c.recv.next.val) y = true)
    (hrs : receiveState a p = some rs) (hnext : rs.next = UInt32.ofNat c.recv.next.val)
    (hpend : rs.finDone = false) (hrsfin : rs.fin = keptPeerFin c)
    (hqueued : ∀ y ∈ rs.queued,
      (∃ r ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
        ∃ q, r.1 ≤ q ∧ q < r.2 ∧ y = UInt32.ofNat q) ∨ rs.fin = some y)
    (habove : ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      c.recv.next.val < r.1)
    (hbacked : (keptPeerFin c).isSome = true →
      ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
        r.2 = c.recv_cold.early_fin.val)
    (hwithin : ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      r.1 < r.2 ∧ r.2 ≤ c.recv.edge.val)
    (hproto : inc'.proto = p ++ [.received x] ++ ps) (hagreed : inc'.agreed = a)
    (hps : ∀ e ∈ ps, e.rx? = none)
    (hdone : ∃ rs', receiveState a (p ++ [.received x]) = some rs' ∧ rs'.finDone = true) :
    EarlyLastNewest lwE c' inc' := by
  refine TcpLayerTopSackNewest.earlyLastNewest_of_none fun y hy _ => ?_
  rw [hproto, hagreed, TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _ hps] at hy
  have hfinpos : ∀ F, keptPeerFin c = some F →
      ∃ q, c.recv.next.val < q ∧ q < c.recv.edge.val ∧ F = UInt32.ofNat q := by
    intro F hF
    obtain ⟨r, hr, hr2⟩ := hbacked (by rw [hF]; rfl)
    unfold keptPeerFin at hF
    split at hF
    · rename_i hk
      obtain rfl := Option.some.inj hF
      have h1 := habove r hr
      have h2 := (hwithin r hr).1
      exact ⟨c.recv_cold.early_fin.val, by omega, hk.2.2, rfl⟩
    · cases hF
  have hrsfin' : rs.fin = none ∨
      ∃ F, c.recv.next.val < F ∧ F < c.recv.edge.val ∧ rs.fin = some (UInt32.ofNat F) := by
    cases hk : keptPeerFin c with
    | none => exact Or.inl (by rw [hrsfin, hk])
    | some F =>
      obtain ⟨q, h1, h2, rfl⟩ := hfinpos F hk
      exact Or.inr ⟨q, h1, h2, by rw [hrsfin, hk]⟩
  have hq' : ∀ y ∈ rs.queued,
      ∃ q, c.recv.next.val < q ∧ q < c.recv.edge.val ∧ y = UInt32.ofNat q := by
    intro y hy
    rcases hqueued y hy with ⟨r, hr, q, h1, h2, rfl⟩ | hf
    · have := habove r hr
      have := (hwithin r hr).2
      exact ⟨q, by omega, by omega, rfl⟩
    · rw [hrsfin] at hf
      exact hfinpos y hf
  rw [TcpLayerTopSackNewest.newestOctet_snoc_open_finDone a p x _ _ hpeer hsyn hrxn hrxw hnext_lo
    hnext_le hspan hdlen hsa rs hrs hnext hpend hrsfin' hq' hdone y] at hy
  cases hy

end TcpLayerTopDataGeneralGoEarlyLast
