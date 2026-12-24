import StackProofs.Top.Glue.PollEgressLinkClockLeaves
import StackProofs.Top.Glue.PollNativeV4Slot
import CoreProofs.Lemmas.Loop.Admissible
import Library
import IpLayer.Effect.PathMtuClock
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_header
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_want
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_prepare
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_emit
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_unsent
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_deferred
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_lower_progress
import FictionetLayerIp.Groups.routes_earliest_expiry6_loop
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wrap
import FictionetLayerIp.Groups.wrap6
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_deferred_for

/-! Pure native IP-layer clock preservation leaves (`ip.host.now ≤ bound` and
`ip.host.now = old`) for egress operations (`prepare`, `emit`, `wrap`,
`unsent`, `deferred_for`, `lower_progress`). Independent of `IpRel` and
configuration models. -/

open Aeneas Aeneas.Std Result fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

private theorem ip_host_tick_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now eff : U64} {bound : Nat}
    (ht : fictionet_layer_ip.Host.tick mem h now = ok (eff, h'))
    (hh : h.now.val ≤ bound) (hn : now.val ≤ bound) : h'.now.val ≤ bound := by
  unfold fictionet_layer_ip.Host.tick at ht
  obtain ⟨n1, hct, ht⟩ := Library.bind_ok_inv ht
  have h1 := call_time_val_le hct
  split at ht
  · cases (Library.ok_pair_inj ht).2; dsimp only; omega
  · cases (Library.ok_pair_inj ht).2; exact hh

private theorem ip_host_set_now_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    (hs : fictionet_layer_ip.Host.set_now mem h now = ok h')
    (hh : h.now.val ≤ bound) (hn : now.val ≤ bound) : h'.now.val ≤ bound := by
  unfold fictionet_layer_ip.Host.set_now at hs
  obtain ⟨n1, hct, hs⟩ := Library.bind_ok_inv hs
  have h1 := call_time_val_le hct
  obtain ⟨i, hi, hs⟩ := Library.bind_ok_inv hs
  have hi_le : i.val ≤ bound := by split at hi <;> (cases Library.ok_inj hi; omega)
  pop2 hs
  split at hs <;> (cases Library.ok_inj hs; dsimp only; omega)

private theorem ip_v4_send_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ends : U32 × U32} {msg : fictionet_proto_ip.icmp.Message} {data : Slice U8}
    (hs : fictionet_layer_ip.v4.send mem h ends msg data = ok h') : h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
  unfold fictionet_layer_ip.v4.send at hs
  pop hs; pop hs; split at hs
  · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
  · obtain ⟨o, _, hs⟩ := Library.bind_ok_inv hs
    cases o with
    | none => cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
    | some _ =>
      obtain ⟨⟨o1, _⟩, _, hs⟩ := Library.bind_ok_inv hs
      simp only [Std.uncurry_apply_pair] at hs
      cases o1 with
      | none => cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
      | some _ =>
        dsimp +zetaHave only at hs
        split at hs
        · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
        · pop2 hs; pop2 hs; pop hs; pop2 hs; pop2 hs; pop2 hs
          split at hs
          · pop2 hs; pop2 hs; pop2 hs
            split at hs
            · pop hs; cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
            · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
          · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩

private theorem ip_v4_timed_out_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {g : fictionet_layer_ip.reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {at_ : Usize} {now : U64}
    (ht : fictionet_layer_ip.v4.timed_out mem h g at_ now = ok h') : h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
  unfold fictionet_layer_ip.v4.timed_out at ht
  pop ht; pop2 ht; split at ht
  · split at ht
    · cases Library.ok_inj ht; exact ⟨rfl, rfl⟩
    · pop ht; split at ht
      · cases Library.ok_inj ht; exact ⟨rfl, rfl⟩
      · pop ht; pop ht; pop2 ht; pop ht; pop ht; pop2 ht; pop ht; pop ht; pop ht
        pop ht; pop ht; pop ht; pop ht
        split at ht
        · split at ht
          · pop ht; pop ht; split at ht
            · cases Library.ok_inj ht; exact ⟨rfl, rfl⟩
            · pop ht; pop ht; exact ip_v4_send_keeps ht
          · pop ht; pop ht; exact ip_v4_send_keeps ht
        · cases Library.ok_inj ht; exact ⟨rfl, rfl⟩
  · cases Library.ok_inj ht; exact ⟨rfl, rfl⟩

private theorem ip_v6_send_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ends : U128 × U128} {msg : fictionet_proto_ip.icmp.Message}
    {data : Std.Array (Slice U8) 3#usize} {room : Usize}
    (hs : fictionet_layer_ip.v6.send mem h ends msg data room = ok h') : h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
  unfold fictionet_layer_ip.v6.send at hs
  pop hs; dsimp +zetaHave only at hs; split at hs
  · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
  · pop hs; pop hs; split at hs
    · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
    · pop hs; pop hs; pop hs; split at hs
      · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
      · pop hs; pop hs; pop hs; pop hs
        obtain ⟨o, _, hs⟩ := Library.bind_ok_inv hs
        cases o with
        | none => cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
        | some _ =>
          obtain ⟨⟨o1, _⟩, _, hs⟩ := Library.bind_ok_inv hs
          simp only [Std.uncurry_apply_pair] at hs
          cases o1 with
          | none => cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
          | some _ =>
            dsimp only at hs
            split at hs
            · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
            · pop2 hs; pop hs; pop2 hs; pop hs; pop hs; pop hs; pop2 hs; pop hs; pop hs
              pop2 hs; pop hs; pop2 hs
              obtain ⟨⟨r, _⟩, _, hs⟩ := Library.bind_ok_inv hs
              simp only [Std.uncurry_apply_pair] at hs
              cases r with
              | Err _ => cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
              | Ok i22 =>
                dsimp only at hs
                split at hs
                · pop2 hs; pop2 hs; pop2 hs
                  split at hs
                  · pop hs; cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
                  · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩
                · cases Library.ok_inj hs; exact ⟨rfl, rfl⟩

private theorem ip_v6_report_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {cast : fictionet_interface_packets.LinkCast}
    {invoking : Std.Array (Slice U8) 3#usize} {rep : fictionet_layer_ip.v6.Report6}
    (hr : fictionet_layer_ip.v6.report mem h now cast invoking rep = ok h') : h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
  have finish : ∀ {src dst : U128} {s : Slice U8},
      (do
        let o1 ← fictionet_layer_ip.Host.next_hop6 mem h src
        let b3 := core.option.Option.is_none o1
        if b3 then ok h
        else if h.icmp.len >= h.icmp.count then ok h
        else do
          let (b4, l) ← fictionet_layer_ip.icmp.Limit.take h.limit now
          if b4 then do
            let i ← fictionet_layer_ip.v6.MTU_MIN - fictionet_layer_ip.v6.HEADER
            let room ← i - 8#usize
            let first ← fictionet_layer_ip.v6.cut s room
            let s1 ← Array.index_usize invoking 1#usize
            let i1 := Slice.len first
            let i2 ← room - i1
            let second ← fictionet_layer_ip.v6.cut s1 i2
            let s2 ← Array.index_usize invoking 2#usize
            let i3 := Slice.len first
            let i4 ← room - i3
            let i5 := Slice.len second
            let i6 ← i4 - i5
            let third ← fictionet_layer_ip.v6.cut s2 i6
            fictionet_layer_ip.v6.send mem { h with limit := l } (src, dst) rep.error
              (Array.make 3#usize [ first, second, third ]) room
          else ok { h with limit := l }) = ok h' → h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
    intro src dst s hfin
    pop hfin; dsimp +zetaHave only at hfin; split at hfin
    · cases Library.ok_inj hfin; exact ⟨rfl, rfl⟩
    · split at hfin
      · cases Library.ok_inj hfin; exact ⟨rfl, rfl⟩
      · pop2 hfin; split at hfin
        · pop hfin; pop hfin; pop hfin; pop hfin; pop hfin; pop hfin; pop hfin; pop hfin; pop hfin; pop hfin
          have hEq := ip_v6_send_keeps hfin
          exact hEq
        · cases Library.ok_inj hfin; exact ⟨rfl, rfl⟩
  unfold fictionet_layer_ip.v6.report at hr
  obtain ⟨s0, _, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨o, _, hr⟩ := Library.bind_ok_inv hr
  cases o with
  | none => cases Library.ok_inj hr; exact ⟨rfl, rfl⟩
  | some fixed =>
    obtain ⟨b, _, hr⟩ := Library.bind_ok_inv hr
    by_cases hsrc : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || b) = true
    · rw [ite_eq_left hsrc] at hr; cases Library.ok_inj hr; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hsrc] at hr
      obtain ⟨b1, _, hr⟩ := Library.bind_ok_inv hr
      have hcast : ∀ (isUni : Bool),
          (if ((b1 || (¬ isUni)) && (¬ rep.group)) then ok h
           else do
             let b2 ← fictionet_layer_ip.v6.Host.own6 mem h fixed.destination
             if b2 then do
               let o1 ← fictionet_layer_ip.Host.next_hop6 mem h fixed.source
               let b3 := core.option.Option.is_none o1
               if b3 then ok h
               else if h.icmp.len >= h.icmp.count then ok h
               else do
                 let (b4, l) ← fictionet_layer_ip.icmp.Limit.take h.limit now
                 if b4 then do
                   let i ← fictionet_layer_ip.v6.MTU_MIN - fictionet_layer_ip.v6.HEADER
                   let room ← i - 8#usize
                   let first ← fictionet_layer_ip.v6.cut s0 room
                   let s1 ← Array.index_usize invoking 1#usize
                   let i1 := Slice.len first
                   let i2 ← room - i1
                   let second ← fictionet_layer_ip.v6.cut s1 i2
                   let s2 ← Array.index_usize invoking 2#usize
                   let i3 := Slice.len first
                   let i4 ← room - i3
                   let i5 := Slice.len second
                   let i6 ← i4 - i5
                   let third ← fictionet_layer_ip.v6.cut s2 i6
                   fictionet_layer_ip.v6.send mem { h with limit := l } (fixed.source, fixed.destination)
                     rep.error (Array.make 3#usize [ first, second, third ]) room
                 else ok { h with limit := l }
             else if h.v6_len > 0#usize then do
               let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6
               let c ← Slice.index_usize s1 0#usize
               let o1 ← fictionet_layer_ip.Host.next_hop6 mem h fixed.source
               let b3 := core.option.Option.is_none o1
               if b3 then ok h
               else if h.icmp.len >= h.icmp.count then ok h
               else do
                 let (b4, l) ← fictionet_layer_ip.icmp.Limit.take h.limit now
                 if b4 then do
                   let i ← fictionet_layer_ip.v6.MTU_MIN - fictionet_layer_ip.v6.HEADER
                   let room ← i - 8#usize
                   let first ← fictionet_layer_ip.v6.cut s0 room
                   let s1 ← Array.index_usize invoking 1#usize
                   let i1 := Slice.len first
                   let i2 ← room - i1
                   let second ← fictionet_layer_ip.v6.cut s1 i2
                   let s2 ← Array.index_usize invoking 2#usize
                   let i3 := Slice.len first
                   let i4 ← room - i3
                   let i5 := Slice.len second
                   let i6 ← i4 - i5
                   let third ← fictionet_layer_ip.v6.cut s2 i6
                   fictionet_layer_ip.v6.send mem { h with limit := l } (fixed.source, c.address)
                     rep.error (Array.make 3#usize [ first, second, third ]) room
                 else ok { h with limit := l }
             else ok h) = ok h' → h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
        intro isUni hbr
        by_cases hgrp : ((b1 || (¬ isUni)) && (¬ rep.group)) = true
        · rw [ite_eq_left hgrp] at hbr; cases Library.ok_inj hbr; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hgrp] at hbr
          obtain ⟨b2, _, hbr⟩ := Library.bind_ok_inv hbr
          by_cases hown : b2 = true
          · rw [ite_eq_left hown] at hbr; exact finish hbr
          · rw [ite_eq_right hown] at hbr
            by_cases hv6 : h.v6_len > 0#usize
            · rw [ite_eq_left hv6] at hbr; pop hbr; pop hbr; exact finish hbr
            · rw [ite_eq_right hv6] at hbr; cases Library.ok_inj hbr; exact ⟨rfl, rfl⟩
      cases cast with
      | Unicast => exact hcast true hr
      | Broadcast => exact hcast false hr
      | Multicast => exact hcast false hr

private theorem ip_v6_timed_out_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {g : fictionet_layer_ip.reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {at_ : Usize} {now : U64}
    (ht : fictionet_layer_ip.v6.timed_out mem h g at_ now = ok h') : h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
  unfold fictionet_layer_ip.v6.timed_out at ht
  obtain ⟨slot, _, ht⟩ := Library.bind_ok_inv ht
  pop ht
  obtain ⟨inv, _, ht⟩ := Library.bind_ok_inv ht
  pop ht
  obtain ⟨tail, _, ht⟩ := Library.bind_ok_inv ht
  obtain ⟨o, _, ht⟩ := Library.bind_ok_inv ht
  cases o with
  | none => pop ht; exact ip_v6_report_keeps ht
  | some p =>
    rcases p with ⟨proto, upper⟩
    dsimp +zetaHave only at ht
    let repAct : Result (fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
      let s ← lift (Array.to_slice slot.zero_quote)
      fictionet_layer_ip.v6.report mem h now slot.cast
        (Array.make 3#usize [inv, s, tail])
        { error := fictionet_proto_ip.icmp.Message.V6TimeExceeded 1#u8, group := false }
    have hrep : repAct = ok h' → h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := fun hr => by
      dsimp only [repAct] at hr; pop hr; exact ip_v6_report_keeps hr
    by_cases h58 : proto = 58#u8
    · subst h58
      have hif : (if upper < tail.len then do
          let i3 ← tail.index_usize upper
          if (decide (i3 < 128#u8) || decide (i3 = 137#u8)) = true then ok h
          else repAct
        else repAct) = ok h' := ht
      split at hif
      · pop hif; split at hif
        · cases Library.ok_inj hif; exact ⟨rfl, rfl⟩
        · exact hrep hif
      · exact hrep hif
    · have hm : (match (generalizing := false) proto with
          | UScalar.mk (58#8) =>
            if upper < tail.len then do
              let i3 ← tail.index_usize upper
              if (decide (i3 < 128#u8) || decide (i3 = 137#u8)) = true then ok h
              else repAct
            else repAct
          | _ => repAct) = ok h' := ht
      split at hm
      · exact absurd rfl h58
      · exact hrep hm

/-- `Ip.expire` leaves the clock at most at the later of itself and the time of the call, and the
IPv4 Redirect and the last IPv4 route as they were. -/
theorem ip_expire_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    (h : fictionet_layer_ip.Ip.expire mem s now = ok s')
    (hs : s.host.now.val ≤ bound) (hn : now.val ≤ bound) :
    s'.host.now.val ≤ bound ∧ v4SlotOf s'.host = v4SlotOf s.host := by
  have hLoop : ∀ (n1 : U64), n1.val ≤ bound →
      ∀ (ip : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) res,
        fictionet_layer_ip.Ip.expire_loop mem ip n1 at_ = ok res →
        ip.host.now.val ≤ bound → res.1.now.val ≤ bound ∧ v4SlotOf res.1 = v4SlotOf ip.host := by
    intro n1 hn1
    apply fictionet_layer_ip.Ip.expire_loop.fixpoint_induct mem n1
      (motive := fun loop => ∀ ip at_ res, loop ip at_ = ok res →
        ip.host.now.val ≤ bound → res.1.now.val ≤ bound ∧ v4SlotOf res.1 = v4SlotOf ip.host)
    · exact Loop.answers_admissible2 _
    · intro loop ih ip at_ res hrun hip
      dsimp only at hrun
      split at hrun
      · pop hrun
        obtain ⟨ip1, hend, hrun⟩ := Library.bind_ok_inv hrun
        pop hrun
        have hip1 : ip1.host.now.val ≤ bound ∧ v4SlotOf ip1.host = v4SlotOf ip.host := by
          split at hend
          · unfold fictionet_layer_ip.Ip.end_slot at hend
            obtain ⟨n2, hct, hend⟩ := Library.bind_ok_inv hend
            have h2 := call_time_val_le hct
            obtain ⟨i, hi, hend⟩ := Library.bind_ok_inv hend
            have hi' : i.val ≤ bound := by
              split at hi <;> cases Library.ok_inj hi <;> omega
            obtain ⟨slot, _, hend⟩ := Library.bind_ok_inv hend
            pop hend
            obtain ⟨h1', hh1, hend⟩ := Library.bind_ok_inv hend
            pop hend; cases Library.ok_inj hend
            split at hh1
            · cases hv : slot.key.version with
              | V4 => rw [hv] at hh1; obtain ⟨now_, slot4⟩ := ip_v4_timed_out_keeps hh1; exact ⟨by rw [now_]; dsimp only; omega, slot4⟩
              | V6 => rw [hv] at hh1; obtain ⟨now_, slot4⟩ := ip_v6_timed_out_keeps hh1; exact ⟨by rw [now_]; dsimp only; omega, slot4⟩
            · cases Library.ok_inj hh1; exact ⟨by dsimp only; omega, rfl⟩
          · cases Library.ok_inj hend; exact ⟨hip, rfl⟩
        obtain ⟨now_, slot4⟩ := ih ip1 _ res hrun hip1.1
        exact ⟨now_, slot4.trans hip1.2⟩
      · cases Library.ok_inj hrun; exact ⟨hip, rfl⟩
  unfold fictionet_layer_ip.Ip.expire at h
  obtain ⟨n1, hct, h⟩ := Library.bind_ok_inv h
  have hn1 : n1.val ≤ bound := (call_time_val_le hct).trans hn
  obtain ⟨⟨h0, t, t1, i, i1, i2, i3, i4, o, i5⟩, hrun, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases Library.ok_inj h
  exact hLoop n1 hn1 s 0#usize _ hrun hs

/-- An offered header is the head of the returned native ICMP queue. -/
theorem ip_prepare_some_front {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {header : layer.Header (fictionet_interface_packets.Frame U32)}
    (run : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem s now = ok (some header, s')) :
    fictionet_layer_ip.icmp.Icmp.front mem s'.host.icmp = ok (some header) := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  obtain ⟨tick, _, run⟩ := Library.bind_ok_inv run
  iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ready, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨offered, front, run⟩ := Library.bind_ok_inv run
  cases offered with
  | none =>
    cases (Library.ok_pair_inj run).1
  | some unit =>
    simp only [lift, bind_ok] at run
    have unblocked {next}
        (clear : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
          mem ready = ok next)
        (result : ok (some unit, next) = ok (some header, s')) :
        fictionet_layer_ip.icmp.Icmp.front mem s'.host.icmp = ok (some header) := by
      unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at clear
      cases Library.ok_inj clear
      obtain ⟨head, state⟩ := Library.ok_pair_inj result
      rw [← head, ← state]
      exact front
    cases retry : ready.retry with
    | none =>
      simp only [retry] at run
      split at run
      · cases (Library.ok_pair_inj run).1
      · obtain ⟨head, state⟩ := Library.ok_pair_inj run
        rw [← head, ← state]
        exact front
    | some pair =>
      obtain ⟨hop, waiting⟩ := pair
      simp only [retry, Std.uncurry_apply_pair] at run
      obtain ⟨same, _, run⟩ := Library.bind_ok_inv run
      cases same with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, clear, result⟩ := Library.bind_ok_inv run
        exact unblocked clear result
      | true =>
        simp only [↓reduceIte] at run
        cases waiting with
        | OnLowerProgress => cases (Library.ok_pair_inj run).1
        | At time =>
          by_cases due : core.cmp.impls.OrdU64.max tick ready.host.now ≥ time
          · simp only [due, ↓reduceIte] at run
            obtain ⟨_, clear, result⟩ := Library.bind_ok_inv run
            exact unblocked clear result
          · simp only [due, ↓reduceIte] at run
            cases (Library.ok_pair_inj run).1

/-- `Ip.prepare` preserves `ip.host.now ≤ bound` whenever `now ≤ bound`. -/
theorem ip_prepare_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem s now = ok (o, s'))
    (hs : s.host.now.val ≤ bound) (hn : now.val ≤ bound) : s'.host.now.val ≤ bound := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at h
  obtain ⟨n1, hct, h⟩ := Library.bind_ok_inv h
  have hn1 : n1.val ≤ bound := (call_time_val_le hct).trans hn
  pop h; pop h
  obtain ⟨h0, hh0, h⟩ := Library.bind_ok_inv h
  have hh0_le : h0.now.val ≤ bound := by
    split at hh0
    · exact ip_host_set_now_clock_le hh0 hs hn1
    · cases Library.ok_inj hh0; exact hs
  obtain ⟨tup, htup, h⟩ := Library.bind_ok_inv h
  have htup_le : tup.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val ≤ bound := by
    split at htup
    · split at htup
      · obtain ⟨⟨_, h1⟩, htick, htup⟩ := Library.bind_ok_inv htup
        simp only [Std.uncurry_apply_pair] at htup
        cases Library.ok_inj htup
        exact ip_host_tick_clock_le htick hh0_le hn1
      · split at htup
        · obtain ⟨⟨_, h1⟩, htick, htup⟩ := Library.bind_ok_inv htup
          simp only [Std.uncurry_apply_pair] at htup
          cases Library.ok_inj htup
          exact ip_host_tick_clock_le htick hh0_le hn1
        · cases Library.ok_inj htup; exact hh0_le
    · cases Library.ok_inj htup; exact hh0_le
  obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
  have hh1_le : h1.now.val ≤ bound := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at hpmtu
    split at hpmtu
    · obtain ⟨⟨_, h1'⟩, htick, hpmtu⟩ := Library.bind_ok_inv hpmtu
      simp only [Std.uncurry_apply_pair] at hpmtu
      cases Library.ok_inj hpmtu
      exact ip_host_tick_clock_le htick htup_le hn1
    · cases Library.ok_inj hpmtu; exact htup_le
  obtain ⟨h2, hsettle, h⟩ := Library.bind_ok_inv h
  have hh2_le : h2.now.val ≤ bound := by
    split at hsettle
    · unfold fictionet_layer_ip.Host.settle_owed at hsettle
      pop2 hsettle; pop hsettle; pop hsettle; pop hsettle; pop2 hsettle
      split at hsettle
      · obtain ⟨⟨_, h2'⟩, htick, hsettle⟩ := Library.bind_ok_inv hsettle
        simp only [Std.uncurry_apply_pair] at hsettle
        cases Library.ok_inj hsettle
        exact ip_host_tick_clock_le htick hh1_le hn1
      · cases Library.ok_inj hsettle; exact hh1_le
    · cases Library.ok_inj hsettle; exact hh1_le
  obtain ⟨s1, hexp, h⟩ := Library.bind_ok_inv h
  have hs1_le : s1.host.now.val ≤ bound := by
    split at hexp
    · obtain ⟨eff, heff, hexp⟩ := Library.bind_ok_inv hexp
      have heff_le : eff.val ≤ bound := by
        split at heff <;> (cases Library.ok_inj heff; first | exact hn1 | exact hh2_le)
      pop hexp; split at hexp
      · exact (ip_expire_keeps hexp hh2_le heff_le).1
      · cases Library.ok_inj hexp; exact hh2_le
    · cases Library.ok_inj hexp; exact hh2_le
  obtain ⟨front, _, h⟩ := Library.bind_ok_inv h
  cases front with
  | none => cases (Library.ok_pair_inj h).2; exact hs1_le
  | some _ =>
    pop h
    cases hret : s1.retry with
    | none =>
      rw [hret] at h; dsimp only at h
      split at h <;> (cases (Library.ok_pair_inj h).2; exact hs1_le)
    | some p5 =>
      rw [hret] at h
      rcases p5 with ⟨_, retry⟩
      dsimp only at h
      pop h; split at h
      · cases retry with
        | At _ =>
          dsimp only at h
          split at h
          · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at hunb
            cases Library.ok_inj hunb; exact hs1_le
          · cases (Library.ok_pair_inj h).2; exact hs1_le
        | OnLowerProgress => cases (Library.ok_pair_inj h).2; exact hs1_le
      · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at hunb
        cases Library.ok_inj hunb; exact hs1_le

/-- `Ip.emit` preserves `ip.host.now ≤ bound` whenever `now ≤ bound`. -/
theorem ip_emit_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    {out out' : Slice U8}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      mem s now out = ok (s', out'))
    (hs : s.host.now.val ≤ bound) (hn : now.val ≤ bound) : s'.host.now.val ≤ bound := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, h1⟩, htick, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop2 h; cases (Library.ok_pair_inj h).1
  simpa only using ip_host_tick_clock_le htick hs hn

/-- `Ip.wrap` preserves `ip.host.now ≤ bound` whenever `now ≤ bound`. -/
theorem ip_wrap_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem s now rq out = ok (s', out'))
    (hs : s.host.now.val ≤ bound) (hn : now.val ≤ bound) : s'.host.now.val ≤ bound := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  obtain ⟨n1, hct, h⟩ := Library.bind_ok_inv h
  have hn1 : n1.val ≤ bound := (call_time_val_le hct).trans hn
  obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
  have hi_le : i.val ≤ bound := by
    split at hi <;> (cases Library.ok_inj hi; first | exact hn1 | exact hs)
  pop2 h
  cases hsrc : rq.source with
  | V4 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V6 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact hi_le
    | V4 _ =>
      rw [hdst] at h; pop h; pop h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have hh1_le : h1.now.val ≤ bound := by
        split at hh1
        · unfold fictionet_layer_ip.Host.cache_hop4 at hh1
          pop2 hh1; pop hh1; pop hh1
          split at hh1
          · pop hh1; cases Library.ok_inj hh1; exact hi_le
          · cases Library.ok_inj hh1; exact hi_le
        · cases Library.ok_inj hh1; exact hi_le
      obtain ⟨df, _, h⟩ := Library.bind_ok_inv h
      cases df with
      | Set => pop2 h; cases (Library.ok_pair_inj h).1; exact hh1_le
      | Clear =>
        pop h; obtain ⟨⟨oid, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases oid with
        | none =>
          pop h; split at h
          · cases (Library.ok_pair_inj h).1; exact hh1_le
          · pop h; cases (Library.ok_pair_inj h).1; exact hh1_le
        | some _ => pop2 h; cases (Library.ok_pair_inj h).1; exact hh1_le
  | V6 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V4 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact hi_le
    | V6 _ =>
      rw [hdst] at h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have hh1_le : h1.now.val ≤ bound := by
        split at hh1
        · exact ip_host_set_now_clock_le hh1 hi_le hn1
        · cases Library.ok_inj hh1; exact hi_le
      obtain ⟨⟨h2, _⟩, hw6, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1
      unfold fictionet_layer_ip.wrap6 at hw6
      pop hw6; pop hw6; pop hw6; pop2 hw6; cases (Library.ok_pair_inj hw6).1
      exact hh1_le

/-- `Ip.unsent` leaves `ip.host.now` unchanged. -/
theorem ip_unsent_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      mem s now why = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  pop h; cases Library.ok_inj h; rfl

/-- `Ip.deferred_for` leaves `ip.host.now` unchanged. -/
theorem ip_deferred_for_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {retry : layer.Retry}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      mem s now retry = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at h
  obtain ⟨s1, hdef, h⟩ := Library.bind_ok_inv h
  have h1 : s1.host = s.host := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at hdef
    pop hdef; split at hdef <;> (cases Library.ok_inj hdef; rfl)
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  cases o <;> (cases Library.ok_inj h; rw [h1])

/-- `Ip.lower_progress` leaves `ip.host.now` unchanged. -/
theorem ip_lower_progress_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      mem s = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h; split at h
  · unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; rfl
  · cases Library.ok_inj h; rfl

/-- `Host.path_mtu_clock` preserves `host.now ≤ bound` whenever `now ≤ bound`. -/
theorem ip_host_path_mtu_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    (hpmtu : fictionet_layer_ip.Host.path_mtu_clock mem h now = ok h')
    (hs : h.now.val ≤ bound) (hn : now.val ≤ bound) : h'.now.val ≤ bound := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at hpmtu
  split at hpmtu
  · obtain ⟨⟨_, h1'⟩, htick, hpmtu⟩ := Library.bind_ok_inv hpmtu
    simp only [Std.uncurry_apply_pair] at hpmtu
    cases Library.ok_inj hpmtu
    exact ip_host_tick_clock_le htick hs hn
  · cases Library.ok_inj hpmtu; exact hs

/-- `Ip.header` returns the IP state unchanged. -/
theorem ip_header_keeps_ip {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    {out : layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s rq = ok (out, s')) : s' = s := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at h
  pop h; exact (Library.ok_pair_inj h).2.symm

/-- `Ip.want` leaves `ip.host.now` unchanged. -/
theorem ip_want_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      mem s now rq = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at h
  pop h; pop h; pop h
  split at h
  · pop h
    cases hsrc : rq.source with
    | V4 _ =>
      rw [hsrc] at h
      cases hdst : rq.destination with
      | V4 _ =>
        rw [hdst] at h; pop h; pop h; pop h
        obtain ⟨⟨_, _, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        split at h
        · cases Library.ok_inj h; rfl
        · pop h; split at h
          · pop h; cases Library.ok_inj h; rfl
          · cases Library.ok_inj h; rfl
      | V6 _ =>
        rw [hdst] at h; pop h
        split at h
        · pop h; cases Library.ok_inj h; rfl
        · cases Library.ok_inj h; rfl
    | V6 _ =>
      rw [hsrc] at h; pop h
      split at h
      · pop h; cases Library.ok_inj h; rfl
      · cases Library.ok_inj h; rfl
  · cases Library.ok_inj h; rfl

#print axioms ip_host_path_mtu_clock_le
#print axioms ip_header_keeps_ip
#print axioms ip_want_keeps_now
#print axioms ip_prepare_some_front
#print axioms ip_prepare_clock_le
#print axioms ip_emit_clock_le
#print axioms ip_wrap_clock_le
#print axioms ip_unsent_keeps_now
#print axioms ip_deferred_for_keeps_now
#print axioms ip_lower_progress_keeps_now

end StackGlue.Poll
