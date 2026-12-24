import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import StackProofs.Top.Glue.PollIpPrepareIdleStages

/-! The native check of the message at the head of the ring says that it fits its path. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The message at the head of the ring passes the native check at `now`, and the path estimates of
`q` are aged to `now`: by those estimates it is no longer than its link and its path allow. -/
theorem ip_head_fits_of_check
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {now : U64} {entries active : Slice Pmtu6}
    {frame : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (mtu : 68 ≤ c.mtu.val) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    (pmtu : Pmtu6Related (ipMem R MB) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths)
    (aged : q.aged = now.val) (owed : Owes (ipMem R MB) s.host.icmp (frame :: rest))
    (read : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries)
    (prefixRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := IpLayerPmtu.owedCount s.host } = ok active)
    (headFits : IpHeadFitsAt (ipMem R MB) s.host.icmp active s.host.payload_max.2
      now s.host.config.path_mtu_expiry_ms.2)
    (ipv6 : decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true) :
    frame.bytes.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 frame.bytes)) := by
  rcases headFits with empty | ⟨first, _, gotFirst, check, _⟩
  · have count := owed.frames_len
    rw [empty] at count
    simp at count
  obtain ⟨buffer, bufferRead, wire⟩ := first_bytes_spec (ipMem R MB) s.host.icmp frame rest owed
  have firstEq := Library.ok_inj (bufferRead.symm.trans gotFirst)
  subst first
  have length : buffer.length = frame.bytes.length := by rw [← wire, wire_length]
  obtain ⟨fixed, parsed, parses⟩ := ok_of_spec
    (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => true, fun _ => 0⟩ buffer)
  have decoded : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) buffer.val = frame.bytes := wire
  rw [decoded] at parses
  have is6 := decide_eq_true_eq.mp ipv6
  cases fixed with
  | none =>
    rcases parses with ⟨short, _⟩ | ⟨_, version⟩
    · omega
    · exact (version.2 (show v6Version frame.bytes = 6 from is6.2)).elim
  | some v6 =>
    obtain ⟨forty, _, _, _, _, _, destination⟩ := parses
    obtain ⟨stored, view, _, _, _⟩ := id pmtu
    have entriesEq := Library.ok_inj (view.read.symm.trans read)
    subst entries
    obtain ⟨cachePrefix, otherRead, payloadRead, _⟩ :=
      IpLayerPmtu.owed_cache6_spec (ipMem R MB) { s.host with now := now } stored view
    cases Library.ok_inj (otherRead.symm.trans prefixRead)
    obtain ⟨limit, limitRead, limitValue⟩ :=
      ip_payload_max6_of_readback mtu pmax pmtu now (fun _ => aged) v6.destination (source6 frame.bytes) (trafficClass6 frame.bytes)
    simp only [parsed, bind_ok] at check
    have atNow := (payloadRead v6.destination).trans limitRead
    dsimp only at atNow
    rw [atNow, bind_ok] at check
    simp only [lift, bind_ok] at check
    obtain ⟨total, added, checked⟩ := Library.bind_ok_inv check
    have totalValue := UScalar.add_equiv (UScalar.cast .Usize limit) 40#usize
    rw [added] at totalValue
    have accepted : buffer.length ≤ total.val := by
      have yes := Library.ok_inj checked
      exact decide_eq_true_eq.mp yes
    have key : (⟨true, source6 frame.bytes, natBytes 16 v6.destination.val,
        trafficClass6 frame.bytes⟩ : PathKey) = Whole.key6 frame.bytes := by
      show _ = (⟨true, source6 frame.bytes, destination6 frame.bytes, trafficClass6 frame.bytes⟩ : PathKey)
      rw [IpLayerV6.destination6_eq frame.bytes forty, ← destination]
    rw [key] at limitValue
    have totalSize : total.val = limit.val + 40 := by
      simpa only [U32.cast_Usize_val_eq, show (40#usize : Usize).val = 40 from rfl] using totalValue.2.1
    omega

#print axioms ip_head_fits_of_check

end StackGlue.Poll
