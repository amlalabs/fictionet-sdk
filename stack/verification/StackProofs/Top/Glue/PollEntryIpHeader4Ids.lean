import StackProofs.Top.Driven.Call
import StackProofs.Effect.Tx.Memory
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Identification4
import IpLayer.Effect.HeaderTo
import IpLayer.Lemmas.V4.Base.V4Send
import Ip.Facts.Machines

/-! IPv4 identification steps shared by the configured and native header proofs:
admission (`Ready4` or postponed), the identification taken by `wrap`, and the
sent-datagram identification history after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section Header4Ids

variable {R MB : Usize}

theorem header4_wrapped_history
    {before after : id4.Identifications} {clock : U64} {t previous mdl : Nat}
    {history : List (Nat × Nat × Ipv4Datagram)} {d : Ipv4Datagram} {id : U16}
    {tuple : id4.Tuple} {df : Bool}
    (valid : IpLayerId4.Valid before)
    (saved : Ipv4IdHistory U64.max previous (IpLayerId4.windows before) history)
    (time : t = clock.val) (later : previous ≤ t) (early : clock.val < U64.max) (alive : 0 < mdl)
    (atomic : df = true → Ipv4Atomic d)
    (key : Ipv4IdKey d = IpLayerId4.key tuple)
    (read : d.header.identification.toNat = id.val)
    (selected : (df = true ∧ after = before) ∨
      ∃ (lifetime : U64) (issued : Nat), lifetime.val = mdl ∧
        IpLayerId4.Issue before after tuple clock lifetime id issued) :
    IpLayerId4.Valid after ∧ Ipv4IdHistory U64.max clock.val (IpLayerId4.windows after)
      (history ++ [(t, mdl, d)]) := by
  subst t
  have current := saved.advance later
  rcases selected with ⟨set, rfl⟩ | ⟨lifetime, issued, rfl, issue⟩
  · exact ⟨valid, current.append_atomic _ alive (atomic set)⟩
  · have equality : d.header.identification = id.bv := BitVec.eq_of_toNat_eq read
    obtain ⟨held, written, lasts, keeps⟩ := issue.written
    refine ⟨issue.valid, current.issue early issue.positive issue.bounded alive
      (equality.trans issue.identification) (by rw [key]; exact written)
      (le_trans (min_le_left _ _) lasts) ?_ ?_ ?_⟩
    · rw [key]; exact keeps
    · rw [key]; exact issue.increment
    · rw [key]; exact issue.other

theorem header4_admit
    (h : StackDriven.IpState R MB) (rq : IpSend U32 Unit) (src dst : U32)
    {address : Option addresses.Address} {most : U32} {hd : layer.Header (Frame U32)}
    (safe : h.host.now.val < U64.max) (limit : Host.payload_max4 (ipMem R MB) h.host dst = ok most)
    (header : header_to rq v4.HEADER most address = ok (.Now hd))
    {df : Bool} (selected : Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok (if df then Df.Set else Df.Clear)) :
    (∃ deadline, Host.header4 (ipMem R MB) h.host rq src dst address = ok .Later ∧
      Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok .Clear ∧
      id4.Identifications.wait h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now = ok (some deadline)) ∨
    IpEffect.Ready4 (ipMem R MB) h.host rq src dst := by
  cases df with
  | true => exact Or.inr (Or.inl selected)
  | false =>
    change Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok .Clear at selected
    obtain ⟨result, wait⟩ := IpLayerId4.wait_total h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now
      (by simpa [U64.max_eq] using safe)
    cases result with
    | none => exact Or.inr (Or.inr ⟨selected, wait⟩)
    | some deadline =>
      refine Or.inl ⟨deadline, ?_, selected, wait⟩
      unfold fictionet_layer_ip.Host.header4; rw [limit, bind_ok, header, bind_ok]
      simp [bind_ok, selected, wait, core.option.Option.is_some]

theorem header4_allocation
    (h : StackDriven.IpState R MB) (rq : IpSend U32 Unit) (src dst : U32)
    (ready : IpEffect.Ready4 (ipMem R MB) h.host rq src dst)
    (valid : IpLayerId4.Valid h.host.ident4) (oldSafe : h.host.now.val < U64.max)
    (eff : U64) (safe : eff.val < U64.max) (later : h.host.now.val ≤ eff.val)
    {df : Bool} (selected : Host.send_df4 (ipMem R MB) { h.host with now := eff } rq.df_mode dst =
      ok (if df then Df.Set else Df.Clear))
    {life : U64} (duration : Host.identification_lifetime (ipMem R MB) h.host = ok life)
    (bounded : life.val = max 120000 (max 1 h.host.config.reassembly_timeout_ms.val))
    (half : life.val ≤ U64.max / 2) (timed : IpLayerId4.TableAt h.host.ident4 h.host.now.val) :
    ∃ (id : U16) (after : id4.Identifications),
      let tuple : id4.Tuple := ⟨src, dst, rq.protocol⟩
      if df then id = 0#u16 ∧ after = h.host.ident4
      else ∃ (lifetime : U64) (issued : Nat),
        Host.identification_lifetime (ipMem R MB) h.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 h.host.config.reassembly_timeout_ms.val) ∧
        id4.Identifications.take h.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue h.host.ident4 after tuple eff lifetime id issued := by
  cases df with
  | true => exact ⟨0#u16, h.host.ident4, rfl, rfl⟩
  | false =>
    rcases ready with set | ⟨_, wait⟩
    · exact False.elim (IpEffect.send_df4_not_cleared (ipMem R MB) later set selected)
    obtain ⟨id, after, issued, take, issue⟩ :=
      IpLayerId4.take_issued h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now eff life
        (by simpa [U64.max_eq] using oldSafe) (by simpa [U64.max_eq] using safe)
        later wait valid half timed
    exact ⟨id, after, life, issued, duration, bounded, take, issue⟩

end Header4Ids

#print axioms header4_wrapped_history
#print axioms header4_admit
#print axioms header4_allocation

end StackGlue.Poll
