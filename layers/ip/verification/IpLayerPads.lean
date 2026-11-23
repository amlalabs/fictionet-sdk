import FictionetLayerIp
import LayerRfc

/-! # IP asks the link for no padding

`pads_nothing`: every header IP answers for a transport's unit (`header`,
`Host::header_for`) asks the link below for a least length of zero, so the
frame is never padded for IP's sake (`Calls.PadsNothing`, the fact the
whole-stack joins take of each layer above the link). The link pads a frame
to its own minimum (Ethernet's 60 octets) by its own rule; IP's datagram
carries its length in its header (Total Length, Payload Length), so padding
after it is not IP's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPads

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)

/-- The IP layer's `Takes` instance, over caller memory `M`. -/
local notation "ipTakes" =>
  Ip.Insts.Fictionet_coreLayerTakesAIpInputSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem

/-- `Host.hop6_for` never answers `Err (Sending.Now _)`. -/
private theorem hop6_for_not_now (self : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : Host.hop6_for mem self rq d = ok (.Err (.Now hd))) : False := by
  unfold Host.hop6_for at h
  cases hsrc : rq.source with
  | V4 _ => simp [hsrc] at h
  | V6 s =>
    simp only [hsrc] at h
    split at h <;> simp only [bind_ok] at h
    all_goals try (simp at h; done)
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    cases hs1 : d >>> 112#i32 with
    | ret sh1 =>
      rw [hs1] at h; simp only [bind_ok] at h
      cases hs2 : d >>> 120#i32 with
      | ret sh2 =>
        rw [hs2] at h; simp only [bind_ok] at h
        split at h
        · simp at h
        · cases hs3 : core.num.U128.from_be_bytes s >>> 120#i32 with
          | ret sh3 =>
            rw [hs3] at h; simp only [bind_ok] at h
            split at h
            · simp at h
            · split at h
              · split at h
                · cases hr : Host.next_hop6 mem self d <;> rw [hr] at h <;> simp at h
                · simp at h
              · rcases hl6 : self.last6 with ⟨lsrc, ldst, lhop⟩
                rw [hl6] at h
                cases lhop with
                | none =>
                  cases hb : Host.holds6 mem self (core.num.U128.from_be_bytes s) with
                  | ret b =>
                    rw [hb] at h
                    cases b with
                    | false => simp at h
                    | true =>
                      cases hr : Host.next_hop6 mem self d <;> rw [hr] at h <;> simp at h
                  | vis _ _ => rw [hb] at h; simp at h
                  | div => rw [hb] at h; simp at h
                | some nh =>
                  change (if ((decide (lsrc = core.num.U128.from_be_bytes s) && decide (ldst = d)) &&
                      (decide (self.routes6_len = 0#usize) || decide (self.now < self.last6_until))) = true then do
                    let a ← fictionet_core.addresses.Address.v6 nh
                    ok (core.result.Result.Ok (some a))
                  else do
                    let b1 ← Host.holds6 mem self (core.num.U128.from_be_bytes s)
                    if b1 = true then do
                      let o1 ← Host.next_hop6 mem self d
                      ok (core.result.Result.Ok o1)
                    else ok (core.result.Result.Err fictionet_core.layer.Sending.Later)) = _ at h
                  split at h
                  · cases ha : fictionet_core.addresses.Address.v6 nh <;> rw [ha] at h <;> simp at h
                  · cases hb : Host.holds6 mem self (core.num.U128.from_be_bytes s) with
                    | ret b =>
                      rw [hb] at h
                      cases b with
                      | false => simp at h
                      | true =>
                        cases hr : Host.next_hop6 mem self d <;> rw [hr] at h <;> simp at h
                    | vis _ _ => rw [hb] at h; simp at h
                    | div => rw [hb] at h; simp at h
          | vis _ _ => rw [hs3] at h; simp at h
          | div => rw [hs3] at h; simp at h
      | vis _ _ => rw [hs2] at h; simp at h
      | div => rw [hs2] at h; simp at h
    | vis _ _ => rw [hs1] at h; simp at h
    | div => rw [hs1] at h; simp at h

private theorem now_branch_least (hdr : Usize) (most : U32)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (nh : fictionet_core.addresses.Address)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : (if rq.payload > most
      then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
      else do
        let i1 ← fictionet_interface_datagrams.length hdr
        let i2 ← i1 + rq.payload
        ok (fictionet_core.layer.Sending.Now
          ({ len := hdr, requested := { next_hop := nh, bytes := i2, tos := rq.tos },
             least := 0#usize } : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))))
      = ok (fictionet_core.layer.Sending.Now hd)) : hd.least.val = 0 := by
  split at h
  · simp at h
  · cases hl : fictionet_interface_datagrams.length hdr with
    | ret l =>
      rw [hl] at h
      simp only [bind_ok] at h
      cases ha : l + rq.payload with
      | ret tot =>
        rw [ha] at h
        simp only [bind_ok, Result.ok.injEq, fictionet_core.layer.Sending.Now.injEq] at h
        rw [← h]; rfl
      | vis _ _ => rw [ha] at h; simp at h
      | div => rw [ha] at h; simp at h
    | vis _ _ => rw [hl] at h; simp at h
    | div => rw [hl] at h; simp at h

private theorem v4_dest_least (hst : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (m4 : U32) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : Std.Array U8 4#usize)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : (do
      let i1 ← core.num.U32.from_be_bytes d >>> 24#i32
      if (i1 = 0#u32) || (i1 = 127#u32)
      then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)
      else
        let hop ← Host.route4 mem hst (core.num.U32.from_be_bytes d)
        match hop with
        | none => ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.NoRoute)
        | some next_hop =>
          if rq.payload > m4
          then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
          else do
            let i2 ← fictionet_interface_datagrams.length v4.HEADER
            let i3 ← i2 + rq.payload
            ok (fictionet_core.layer.Sending.Now
              ({ len := v4.HEADER, requested := { next_hop, bytes := i3, tos := rq.tos },
                 least := 0#usize } : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))))
      = ok (fictionet_core.layer.Sending.Now hd)) : hd.least.val = 0 := by
  cases hs : core.num.U32.from_be_bytes d >>> 24#i32 with
  | ret sh =>
    rw [hs] at h
    simp only [bind_ok] at h
    split at h
    · simp at h
    · cases hr : Host.route4 mem hst (core.num.U32.from_be_bytes d) with
      | ret hop =>
        rw [hr] at h
        simp only [bind_ok] at h
        cases hop with
        | none => simp at h
        | some nh => exact now_branch_least v4.HEADER m4 rq nh hd h
      | vis _ _ => rw [hr] at h; simp at h
      | div => rw [hr] at h; simp at h
  | vis _ _ => rw [hs] at h; simp at h
  | div => rw [hs] at h; simp at h

private theorem v4_ttl_least (hst : Host M A4 A6 R4 R6 Sl Re Ms Mb) (m4 : U32) (ttl : U8)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (src d : Std.Array U8 4#usize)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : (if ttl = 0#u8 then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)
      else do
        let source ← lift (core.num.U32.from_be_bytes src)
        let i ← source >>> 24#i32
        if i = 0#u32 then
          if rq.initializing then do
            let destination ← lift (core.num.U32.from_be_bytes d)
            let i1 ← destination >>> 24#i32
            if (i1 = 0#u32) || (i1 = 127#u32)
            then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)
            else
              let hop ← Host.route4 mem hst destination
              match hop with
              | none => ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.NoRoute)
              | some next_hop =>
                if rq.payload > m4
                then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
                else do
                  let i2 ← fictionet_interface_datagrams.length v4.HEADER
                  let i3 ← i2 + rq.payload
                  ok (fictionet_core.layer.Sending.Now
                    ({ len := v4.HEADER, requested := { next_hop, bytes := i3, tos := rq.tos },
                       least := 0#usize } : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
          else ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)
        else do
          let b ← Host.holds4 mem hst source
          if b then do
            let destination ← lift (core.num.U32.from_be_bytes d)
            let i1 ← destination >>> 24#i32
            if (i1 = 0#u32) || (i1 = 127#u32)
            then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)
            else
              let hop ← Host.route4 mem hst destination
              match hop with
              | none => ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.NoRoute)
              | some next_hop =>
                if rq.payload > m4
                then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
                else do
                  let i2 ← fictionet_interface_datagrams.length v4.HEADER
                  let i3 ← i2 + rq.payload
                  ok (fictionet_core.layer.Sending.Now
                    ({ len := v4.HEADER, requested := { next_hop, bytes := i3, tos := rq.tos },
                       least := 0#usize } : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
          else ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments))
      = ok (fictionet_core.layer.Sending.Now hd)) : hd.least.val = 0 := by
  split at h
  · simp at h
  · simp only [lift, bind_ok] at h
    cases hs : core.num.U32.from_be_bytes src >>> 24#i32 with
    | ret sh =>
      rw [hs] at h; simp only [bind_ok] at h
      split at h
      · split at h
        · exact v4_dest_least mem hst m4 rq d hd h
        · simp at h
      · cases hh4 : Host.holds4 mem hst (core.num.U32.from_be_bytes src) with
        | ret b =>
          rw [hh4] at h; simp only [bind_ok] at h
          cases b with
          | false => simp at h
          | true => exact v4_dest_least mem hst m4 rq d hd h
        | vis _ _ => rw [hh4] at h; simp at h
        | div => rw [hh4] at h; simp at h
    | vis _ _ => rw [hs] at h; simp at h
    | div => rw [hs] at h; simp at h

/-- Every header IP answers has least length zero. -/
theorem header_least (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : (ipTakes).LayerInst.header s rq = ok (.Now hd)) : hd.least.val = 0 := by
  rcases s with ⟨⟨cfg, a4, l4, a6, l6, r4, lr4, r6, lr6, now0, last4, l4u, last6, l6u, ident, lim, ic, ⟨m4, m6⟩⟩, rm⟩
  let hst : Host M A4 A6 R4 R6 Sl Re Ms Mb := ⟨cfg, a4, l4, a6, l6, r4, lr4, r6, lr6, now0, last4, l4u, last6, l6u, ident, lim, ic, (m4, m6)⟩
  simp only [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header,
    Host.header_for] at h
  cases hdst : rq.destination with
  | V4 d =>
    rw [hdst] at h
    cases hsrc : rq.source with
    | V6 _ => simp [hsrc] at h
    | V4 src =>
      simp only [hsrc] at h
      cases hhl : rq.hop_limit with
      | none =>
        simp only [hhl, bind_ok] at h
        exact v4_ttl_least mem hst m4 cfg.hop_limit rq src d hd h
      | some hl =>
        simp only [hhl, bind_ok] at h
        exact v4_ttl_least mem hst m4 hl rq src d hd h
  | V6 d =>
    rw [hdst] at h
    simp only [lift, bind_ok] at h
    cases hr : Host.hop6_for mem hst
        { rq with destination := .V6 d, options := () } (core.num.U128.from_be_bytes d) with
    | ret res =>
      rw [hr] at h
      cases res with
      | Err ans =>
        simp only [bind_ok, Result.ok.injEq] at h
        subst h
        exact absurd hr (hop6_for_not_now mem hst
          { rq with destination := .V6 d, options := () } (core.num.U128.from_be_bytes d) hd)
      | Ok hop =>
        simp only [bind_ok] at h
        change (match hop with
          | none => ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.NoRoute)
          | some next_hop =>
            if rq.payload > m6
            then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
            else do
              let i1 ← fictionet_interface_datagrams.length v6.HEADER
              let i2 ← i1 + rq.payload
              ok (fictionet_core.layer.Sending.Now
                ({ len := v6.HEADER, requested := { next_hop, bytes := i2, tos := rq.tos },
                   least := 0#usize } : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))))
          = ok (fictionet_core.layer.Sending.Now hd) at h
        cases hop with
        | none => simp at h
        | some nh => exact now_branch_least v6.HEADER m6 rq nh hd h
    | vis _ _ => rw [hr] at h; simp at h
    | div => rw [hr] at h; simp at h

/-- IP pads nothing (`PadsNothing`), in every state. -/
theorem pads_nothing : Machines.Calls.PadsNothing (ipTakes) (fun _ => True) := by
  intro s rq hd _ h
  rw [header_least mem s rq hd h]
  exact Nat.zero_le _

#print axioms pads_nothing

end IpLayerPads
