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
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem

/-- The `any_ip` leaf of `Host.route6_for` never answers `Err (Sending.Now _)`. -/
private theorem not_now_any_ip (self : Host M A4 A6 R4 R6 Sl Re Ms Mb) (d : U128)
    (s : Std.Array U8 16#usize)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : ((do
      let b2 ← v6.Host.any_ip_ours6 mem self (core.num.U128.from_be_bytes s)
      if b2 = true then do
        let o1 ← Host.next_hop6 mem self d
        ok (core.result.Result.Ok o1)
      else ok (core.result.Result.Err fictionet_core.layer.Sending.Later)) :
        Result (core.result.Result (Option fictionet_core.addresses.Address)
          (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
            fictionet_interface_datagrams.SendRefusal))) =
      ok (core.result.Result.Err (fictionet_core.layer.Sending.Now hd))) : False := by
  cases ha : v6.Host.any_ip_ours6 mem self (core.num.U128.from_be_bytes s) with
  | ret b =>
    rw [ha] at h
    cases b with
    | false => simp at h
    | true => cases hr : Host.next_hop6 mem self d <;> rw [hr] at h <;> simp at h
  | vis _ _ => rw [ha] at h; simp at h
  | div => rw [ha] at h; simp at h

/-- `Host.route6_for` never answers `Err (Sending.Now _)`. -/
private theorem route6_for_not_now (self : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : Host.route6_for mem self rq d = ok (.Err (.Now hd))) : False := by
  unfold Host.route6_for at h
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
              · cases hi : initialization6 { rq with source := .V6 s, options := () } d with
                | ret b =>
                  rw [hi] at h; simp only [bind_ok] at h
                  split at h
                  · cases hr : Host.next_hop6 mem self d <;> rw [hr] at h <;> simp at h
                  · simp at h
                | vis _ _ => rw [hi] at h; simp at h
                | div => rw [hi] at h; simp at h
              · rcases hl6 : self.last6 with ⟨lsrc, ldst, lhop⟩
                rw [hl6] at h
                cases lhop with
                | none =>
                  cases hb : Host.holds6 mem self (core.num.U128.from_be_bytes s) with
                  | ret b =>
                    rw [hb] at h
                    cases b with
                    | false => exact not_now_any_ip mem self d s hd (by simpa using h)
                    | true =>
                      cases hr : Host.next_hop6 mem self d <;> rw [hr] at h <;> simp at h
                  | vis _ _ => rw [hb] at h; simp at h
                  | div => rw [hb] at h; simp at h
                | some nh =>
                  change (if (decide (lsrc = core.num.U128.from_be_bytes s) && decide (ldst = d)) = true then do
                    let a ← fictionet_core.addresses.Address.v6 nh
                    ok (core.result.Result.Ok (some a))
                  else do
                    let b1 ← Host.holds6 mem self (core.num.U128.from_be_bytes s)
                    if b1 = true then do
                      let o1 ← Host.next_hop6 mem self d
                      ok (core.result.Result.Ok o1)
                    else do
                      let b2 ← v6.Host.any_ip_ours6 mem self (core.num.U128.from_be_bytes s)
                      if b2 = true then do
                        let o1 ← Host.next_hop6 mem self d
                        ok (core.result.Result.Ok o1)
                      else ok (core.result.Result.Err fictionet_core.layer.Sending.Later)) = _ at h
                  split at h
                  · cases ha : fictionet_core.addresses.Address.v6 nh <;> rw [ha] at h <;> simp at h
                  · cases hb : Host.holds6 mem self (core.num.U128.from_be_bytes s) with
                    | ret b =>
                      rw [hb] at h
                      cases b with
                      | false => exact not_now_any_ip mem self d s hd (by simpa using h)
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

/-- `Host.hop6_for` never answers `Err (Sending.Now _)`: it passes on what
`Host.route6_for` answers, or refuses a payload longer than the path allows. -/
private theorem hop6_for_not_now (self : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : Host.hop6_for mem self rq d = ok (.Err (.Now hd))) : False := by
  unfold Host.hop6_for at h
  cases hr : Host.route6_for mem self rq d with
  | ret r =>
    rw [hr] at h; simp only [bind_ok] at h
    cases r with
    | Err e =>
      simp only [ok.injEq] at h
      exact route6_for_not_now mem self rq d hd (by rw [hr, h])
    | Ok hop =>
      dsimp only at h
      split at h
      · cases hp : Host.payload_max6 mem self d with
        | ret i =>
          rw [hp] at h; simp only [bind_ok] at h
          split at h <;> simp at h
        | vis _ _ => rw [hp] at h; simp at h
        | div => rw [hp] at h; simp at h
      · simp at h
  | vis _ _ => rw [hr] at h; simp at h
  | div => rw [hr] at h; simp at h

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

private theorem header_to_least (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (len : Usize) (most : U32) (hop : Option fictionet_core.addresses.Address)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : header_to rq len most hop = ok (.Now hd)) : hd.least.val = 0 := by
  unfold header_to at h
  cases hop with
  | none => simp at h
  | some nextHop => exact now_branch_least len most rq nextHop hd h

private theorem least_after {α : Type} (step : Result α)
    (next : α → Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal))
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : (step >>= next) = ok (.Now hd))
    (least : ∀ value, next value = ok (.Now hd) → hd.least.val = 0) : hd.least.val = 0 := by
  cases run : step with
  | ret value => exact least value (by rw [run, bind_tc_ok] at h; exact h)
  | vis _ _ => rw [run] at h; simp at h
  | div => rw [run] at h; simp at h

/-- A header `Host.header_any_ip4` answers has least length zero. -/
private theorem header_any_ip4_least (self : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (dst : U32)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : Host.header_any_ip4 mem self rq dst = ok (.Now hd)) : hd.least.val = 0 := by
  unfold Host.header_any_ip4 at h
  refine least_after _ _ hd h ?_
  intro first rest
  split at rest
  · simp at rest
  · refine least_after _ _ hd rest ?_
    intro found routed
    refine least_after _ _ hd routed ?_
    intro hop addressed
    refine least_after _ _ hd addressed ?_
    intro most header
    exact header_to_least _ _ most hop hd header

/-- Every header IP answers has least length zero. -/
theorem header_least (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : (ipTakes).LayerInst.header s rq = ok (.Now hd)) : hd.least.val = 0 := by
  let hst := s.host
  simp only [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header,
    Host.header_for] at h
  cases hdst : rq.destination with
  | V4 d =>
    rw [hdst] at h
    cases hsrc : rq.source with
    | V6 _ => simp [hsrc] at h
    | V4 src =>
      simp only [hsrc] at h
      cases hhl : rq.hop_limit <;> simp only [hhl, bind_ok] at h
      all_goals
        change (if (_ : U8) = 0#u8 then _ else _) = _ at h
        split at h
        · simp at h
        · simp only [lift, bind_ok] at h
          refine least_after _ _ hd h ?_
          intro first source
          split at source
          all_goals
            refine least_after _ _ hd source ?_
            intro available selected
            cases available with
            | false =>
              first
              | (simp at selected; done)
              | (simp only [Bool.false_eq_true, ↓reduceIte] at selected
                 refine least_after _ _ hd selected ?_
                 intro anyIp chosen
                 cases anyIp with
                 | false => simp at chosen
                 | true =>
                   simp only [↓reduceIte] at chosen
                   exact header_any_ip4_least mem _ _ _ hd chosen)
            | true =>
              simp only [↓reduceIte] at selected
              refine least_after _ _ hd selected ?_
              intro firstDestination destination
              split at destination
              · simp at destination
              · refine least_after _ _ hd destination ?_
                rintro ⟨cache, hop⟩ routed
                refine least_after _ _ hd routed ?_
                intro address addressed
                refine least_after _ _ hd addressed ?_
                intro most header
                exact header_to_least _ _ most address hd header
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
        rcases hp : hst.payload_max with ⟨m4, m6⟩
        change (let (_, most) := hst.payload_max
          header_to { rq with options := () } v6.HEADER most hop) = ok (.Now hd) at h
        rw [hp] at h
        exact header_to_least _ _ m6 hop hd h
    | vis _ _ => rw [hr] at h; simp at h
    | div => rw [hr] at h; simp at h

/-- IP pads nothing (`PadsNothing`), in every state. -/
theorem pads_nothing : Machines.Calls.PadsNothing (ipTakes) (fun _ => True) := by
  intro s rq hd _ h
  rw [header_least mem s rq hd h]
  exact Nat.zero_le _

#print axioms pads_nothing

end IpLayerPads
