import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollEgressNetworkQuiet
import IpLayer.Lemmas.Wire

/-! Native operation decomposition, field-framing, and active zero-source
IPv4-broadcast bootstrap leaves for every `.Sent` `InterfaceOf.udp_step` on
Ethernet and Bare IP.

This module is independent of TCP `.Sent` lower-quiet lemmas and feeds the
single-sourced lower-quiet continuation module `PollUdpSentLowerQuiet`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

section OperationLeaves

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem if_ok_cases {α : Type _} {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = ok r) : t = ok r ∨ e = ok r := by
  by_cases hc : c
  · left; simp only [hc, ↓reduceIte] at h; exact h
  · right; simp only [hc, ↓reduceIte] at h; exact h

/-- A UDP emission request using the zero IPv4 source (`0.0.0.0`) and limited IPv4
broadcast destination (`255.255.255.255`), as used for IPv4 address acquisition. -/
def IsBootstrapBroadcastRequest
    (req : fictionet_interface_datagrams.IpSend U32 Unit) : Prop :=
  ∃ s d, req.source = .V4 s ∧ req.destination = .V4 d ∧
    core.num.U32.from_be_bytes s = 0#u32 ∧
    core.num.U32.from_be_bytes d = core.num.U32.MAX

/-- `Ip.Layer.header` is read-only on IP state. -/
theorem ip_header_eq_self {ip ip' : StackDriven.IpState R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {ans}
    (h : (ipLayer R MB).header ip req = ok (ans, ip')) : ip' = ip := by
  dsimp only [ipLayer] at h
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  exact (Library.ok_pair_inj h).2.symm

/-- `Ip.Layer.wrap` leaves `host.acquiring4` unchanged across all address families
and DF branches. -/
theorem ip_wrap_preserves_acquiring4 {ip ip' : StackDriven.IpState R MB} {now : U64}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {sIn sOut : Slice U8}
    (hw : (ipLayer R MB).wrap ip now req sIn = ok (ip', sOut)) :
    ip'.host.acquiring4 = ip.host.acquiring4 := by
  dsimp only [ipLayer] at hw
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at hw
  iterate 2 obtain ⟨_, -, hw⟩ := Library.bind_ok_inv hw
  obtain ⟨⟨_, _⟩, -, hw⟩ := Library.bind_ok_inv hw; simp only [Std.uncurry_apply_pair] at hw
  cases hsrc : req.source with
  | V4 _ =>
    rw [hsrc] at hw
    cases hdst : req.destination with
    | V6 _ => rw [hdst] at hw; cases (Library.ok_pair_inj hw).1; rfl
    | V4 _ =>
      rw [hdst] at hw; iterate 2 obtain ⟨_, -, hw⟩ := Library.bind_ok_inv hw
      obtain ⟨h1, hh1, hw⟩ := Library.bind_ok_inv hw
      have hacq : h1.acquiring4 = ip.host.acquiring4 := by
        rcases if_ok_cases hh1 with hh1 | hh1
        · unfold fictionet_layer_ip.Host.cache_hop4 at hh1
          obtain ⟨⟨_, _⟩, -, hh1⟩ := Library.bind_ok_inv hh1; simp only [Std.uncurry_apply_pair] at hh1
          iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          rcases if_ok_cases hh1 with hh1 | hh1
          · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1; cases Library.ok_inj hh1; rfl
          · cases Library.ok_inj hh1; rfl
        · cases Library.ok_inj hh1; rfl
      obtain ⟨df, -, hw⟩ := Library.bind_ok_inv hw
      cases df with
      | Set =>
        obtain ⟨⟨_, _⟩, -, hw⟩ := Library.bind_ok_inv hw; cases (Library.ok_pair_inj hw).1; exact hacq
      | Clear =>
        obtain ⟨_, -, hw⟩ := Library.bind_ok_inv hw
        obtain ⟨⟨o, _⟩, -, hw⟩ := Library.bind_ok_inv hw; simp only [Std.uncurry_apply_pair] at hw
        cases o with
        | none =>
          obtain ⟨b, -, hw⟩ := Library.bind_ok_inv hw
          cases b with
          | true => cases (Library.ok_pair_inj hw).1; exact hacq
          | false => obtain ⟨_, -, hw⟩ := Library.bind_ok_inv hw; cases (Library.ok_pair_inj hw).1; exact hacq
        | some _ =>
          obtain ⟨⟨_, _⟩, -, hw⟩ := Library.bind_ok_inv hw; cases (Library.ok_pair_inj hw).1; exact hacq
  | V6 _ =>
    rw [hsrc] at hw
    cases hdst : req.destination with
    | V4 _ => rw [hdst] at hw; cases (Library.ok_pair_inj hw).1; rfl
    | V6 _ =>
      rw [hdst] at hw; obtain ⟨h1, hh1, hw⟩ := Library.bind_ok_inv hw
      have hacq1 : h1.acquiring4 = ip.host.acquiring4 := by
        rcases if_ok_cases hh1 with hh1 | hh1
        · unfold fictionet_layer_ip.Host.set_now at hh1
          obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨⟨_, _⟩, -, hh1⟩ := Library.bind_ok_inv hh1; simp only [Std.uncurry_apply_pair] at hh1
          rcases if_ok_cases hh1 with hh1 | hh1 <;> (cases Library.ok_inj hh1; rfl)
        · cases Library.ok_inj hh1; rfl
      obtain ⟨⟨h2, _⟩, hw6, hw⟩ := Library.bind_ok_inv hw; simp only [Std.uncurry_apply_pair] at hw
      cases (Library.ok_pair_inj hw).1
      unfold fictionet_layer_ip.wrap6 at hw6
      iterate 3 obtain ⟨_, -, hw6⟩ := Library.bind_ok_inv hw6
      obtain ⟨⟨_, _⟩, -, hw6⟩ := Library.bind_ok_inv hw6; simp only [Std.uncurry_apply_pair] at hw6
      cases (Library.ok_pair_inj hw6).1; exact hacq1

/-- `Link.wrap_resolved` leaves the link state completely unchanged on any IPv4
next hop. -/
theorem link_wrap_resolved_v4_eq_self {l l' : StackDriven.LinkState} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {a : Std.Array U8 4#usize}
    {mac : Std.Array U8 6#usize} {sIn sOut : Slice U8} (hHop : req.next_hop = .V4 a)
    (hw : fictionet_layer_link.Link.wrap_resolved linkMem l now req mac sIn = ok (l', sOut)) :
    l' = l := by
  unfold fictionet_layer_link.Link.wrap_resolved at hw
  cases hm : l.medium <;> simp only [hm, Std.bind_ok, Std.uncurry_apply_pair] at hw
  · simp only [Bool.false_eq_true, ↓reduceIte, hHop] at hw
    iterate 2 obtain ⟨_, -, hw⟩ := Library.bind_ok_inv hw
    have hEq := (Library.ok_pair_inj hw).1.symm; cases l; simp only at hm; subst hm; exact hEq
  · simp only [↓reduceIte] at hw
    have hEq := (Library.ok_pair_inj hw).1.symm; cases l; simp only at hm; subst hm; exact hEq

/-- `Link.wrap_resolved` leaves the link state completely unchanged on Bare IP
medium regardless of next-hop family. -/
theorem link_wrap_resolved_ip_medium_eq_self {l l' : StackDriven.LinkState} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {sIn sOut : Slice U8} (hMed : l.medium = .Ip)
    (hw : fictionet_layer_link.Link.wrap_resolved linkMem l now req mac sIn = ok (l', sOut)) :
    l' = l := by
  unfold fictionet_layer_link.Link.wrap_resolved at hw
  simp only [hMed, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at hw
  have hEq := (Library.ok_pair_inj hw).1.symm; cases l; simp only at hMed; subst hMed; exact hEq

/-- On Ethernet, `Link.send_to` for the limited IPv4 broadcast next hop
(`255.255.255.255`) resolves to the broadcast MAC and leaves the link state
completely unchanged whenever `cached_link` returns `none`. -/
theorem link_send_to_broadcast_eq_self {l l' : StackDriven.LinkState}
    {req : fictionet_interface_packets.Frame U32} {a : Std.Array U8 4#usize}
    {mac : Std.Array U8 6#usize} (hMed : l.medium = .Ethernet) (hHop : req.next_hop = .V4 a)
    (hBcast : core.num.U32.from_be_bytes a = core.num.U32.MAX)
    (hNoCache : fictionet_layer_link.Link.cached_link linkMem l core.num.U32.MAX l.now = ok none)
    (hSend : fictionet_layer_link.Link.send_to linkMem l req = ok (.Now mac, l')) :
    mac = fictionet_layer_link.BROADCAST ∧ l' = l := by
  unfold fictionet_layer_link.Link.send_to at hSend
  obtain ⟨⟨s, l1⟩, hprep, hSend⟩ := Library.bind_ok_inv hSend; simp only [Std.uncurry_apply_pair] at hSend
  cases s with
  | Later | Never _ => simp only [ok.injEq, Prod.mk.injEq] at hSend; cases hSend.1
  | Now hdr =>
    simp only [ok.injEq, Prod.mk.injEq] at hSend; obtain ⟨hMac, rfl⟩ := hSend; cases hMac
    unfold fictionet_layer_link.Link.prepare_header at hprep
    obtain ⟨sDec, hdec, hprep⟩ := Library.bind_ok_inv hprep
    unfold fictionet_layer_link.Link.decide at hdec
    obtain ⟨b, -, hdec⟩ := Library.bind_ok_inv hdec
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdec; cases Library.ok_inj hdec
      cases (Library.ok_pair_inj hprep).1
    | true =>
      simp only [↓reduceIte] at hdec; obtain ⟨b1, -, hdec⟩ := Library.bind_ok_inv hdec
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdec
        obtain ⟨_, -, hdec⟩ := Library.bind_ok_inv hdec; cases Library.ok_inj hdec
        cases (Library.ok_pair_inj hprep).1
      | true =>
        simp only [↓reduceIte, hMed, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, hHop] at hdec
        have hlEq : ({ l with medium := .Ethernet } : StackDriven.LinkState) = l := by
          cases l; simp only at hMed; subst hMed; rfl
        rw [hlEq] at hdec
        unfold fictionet_layer_link.Link.destination_slot at hdec
        simp only [lift, Std.bind_ok, hBcast, hNoCache, ↓reduceIte, Std.uncurry_apply_pair] at hdec
        obtain ⟨b3, -, hdec⟩ := Library.bind_ok_inv hdec
        cases b3 with
        | true =>
          simp only [↓reduceIte] at hdec; cases Library.ok_inj hdec
          cases (Library.ok_pair_inj hprep).1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hdec; cases Library.ok_inj hdec
          change (if (core.num.Usize.MAX != core.num.Usize.MAX) = true then _ else
            ok (layer.Sending.Now
              { len := fictionet_layer_link.HEADER, requested := fictionet_layer_link.BROADCAST,
                least := fictionet_layer_link.MIN_FRAME }, l)) = ok (layer.Sending.Now hdr, l1) at hprep
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hprep
          obtain ⟨hH, rfl⟩ := Library.ok_pair_inj hprep; cases hH; exact ⟨rfl, rfl⟩

private theorem header4_preserves_next_hop {h : StackIpHost R MB}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {src dst : U32}
    {hop : Option addresses.Address} {hdr : layer.Header (fictionet_interface_packets.Frame U32)}
    (hh : fictionet_layer_ip.Host.header4 (ipMem R MB) h send src dst hop = ok (.Now hdr)) :
    hop = some hdr.requested.next_hop := by
  unfold fictionet_layer_ip.Host.header4 at hh
  obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
  obtain ⟨header, hto, hh⟩ := Library.bind_ok_inv hh
  obtain ⟨b, hb, hh⟩ := Library.bind_ok_inv hh
  cases header with
  | Later | Never _ =>
    cases Library.ok_inj hb; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hh; cases hh
  | Now h0 =>
    have hhop : hop = some h0.requested.next_hop := by
      unfold fictionet_layer_ip.header_to at hto
      cases hop with
      | none => simp only [ok.injEq] at hto; cases hto
      | some nh =>
        rcases if_ok_cases hto with hto | hto
        · simp only [ok.injEq] at hto; cases hto
        · obtain ⟨_, -, hto⟩ := Library.bind_ok_inv hto
          obtain ⟨_, -, hto⟩ := Library.bind_ok_inv hto
          cases Library.ok_inj hto; rfl
    cases Library.ok_inj hb; simp only [↓reduceIte] at hh
    obtain ⟨df, -, hh⟩ := Library.bind_ok_inv hh; obtain ⟨b1, hb1, hh⟩ := Library.bind_ok_inv hh
    cases df with
    | Set =>
      cases Library.ok_inj hb1; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hh
      cases hh; exact hhop
    | Clear =>
      cases Library.ok_inj hb1; simp only [↓reduceIte] at hh
      obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
      rcases if_ok_cases hh with hh | hh <;> (simp only [ok.injEq] at hh; cases hh; try exact hhop)

/-- Any successful IPv4 `Host.header_for` returns an IPv4 source and an IPv4 next hop. -/
theorem header_for_v4_next_hop_v4 {h : StackIpHost R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {d : Std.Array U8 4#usize}
    {hdr : layer.Header (fictionet_interface_packets.Frame U32)} (hDst : req.destination = .V4 d)
    (hh : fictionet_layer_ip.Host.header_for (ipMem R MB) h req = ok (.Now hdr)) :
    (∃ s, req.source = .V4 s) ∧ (∃ nh, hdr.requested.next_hop = .V4 nh) := by
  have hHopOfOpt : ∀ {hop : Option U32} {hop1 : Option addresses.Address},
      (match hop with
        | none => ok none
        | some nh => do let a ← addresses.Address.v4 nh; ok (some a)) = ok hop1 →
      hop1 = some hdr.requested.next_hop → ∃ nh, hdr.requested.next_hop = .V4 nh := by
    intro hop hop1 hm heq
    cases hop with
    | none => cases Library.ok_inj hm; cases heq
    | some nh =>
      unfold addresses.Address.v4 at hm; simp only [lift, Std.bind_ok, ok.injEq] at hm
      rw [← hm] at heq; exact ⟨core.num.U32.to_be_bytes nh, (Option.some.inj heq).symm⟩
  unfold fictionet_layer_ip.Host.header_for at hh; simp only [hDst] at hh
  cases hSrc : req.source with
  | V6 _ => simp only [hSrc, ok.injEq] at hh; cases hh
  | V4 s =>
    simp only [hSrc] at hh; refine ⟨⟨s, rfl⟩, ?_⟩
    obtain ⟨⟨_, _, _⟩, -, hh⟩ := Library.bind_ok_inv hh; simp only [Std.uncurry_apply_pair] at hh
    rcases if_ok_cases hh with hh | hh
    · simp only [ok.injEq] at hh; cases hh
    · iterate 3 obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
      rcases if_ok_cases hh with hh | hh
      · obtain ⟨b, -, hh⟩ := Library.bind_ok_inv hh
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hh; cases hh
        | true =>
          simp only [↓reduceIte] at hh; obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
          rcases if_ok_cases hh with hh | hh
          · simp only [ok.injEq] at hh; cases hh
          · obtain ⟨⟨_, hop⟩, -, hh⟩ := Library.bind_ok_inv hh; simp only [Std.uncurry_apply_pair] at hh
            obtain ⟨hop1, hmap, hh⟩ := Library.bind_ok_inv hh
            exact hHopOfOpt hmap (header4_preserves_next_hop hh)
      · obtain ⟨b, -, hh⟩ := Library.bind_ok_inv hh
        cases b with
        | true =>
          simp only [↓reduceIte] at hh; obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
          rcases if_ok_cases hh with hh | hh
          · simp only [ok.injEq] at hh; cases hh
          · obtain ⟨⟨_, hop⟩, -, hh⟩ := Library.bind_ok_inv hh; simp only [Std.uncurry_apply_pair] at hh
            obtain ⟨hop1, hmap, hh⟩ := Library.bind_ok_inv hh
            exact hHopOfOpt hmap (header4_preserves_next_hop hh)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hh; obtain ⟨b1, -, hh⟩ := Library.bind_ok_inv hh
          cases b1 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hh; cases hh
          | true =>
            simp only [↓reduceIte] at hh; unfold fictionet_layer_ip.Host.header_any_ip4 at hh
            obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
            rcases if_ok_cases hh with hh | hh
            · simp only [ok.injEq] at hh; cases hh
            · obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
              rcases if_ok_cases hh with hh | hh
              · simp only [ok.injEq] at hh; cases hh
              obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
              obtain ⟨hop1, hmap, hh⟩ := Library.bind_ok_inv hh
              exact hHopOfOpt hmap (header4_preserves_next_hop hh)

/-- For a zero-source (`0.0.0.0`) limited-broadcast (`255.255.255.255`) IPv4 request,
a successful `Host.header_for` derives `initializing = true`, `protocol = UDP`, and
limited-broadcast next hop `255.255.255.255`. -/
theorem header_for_bootstrap_broadcast_plan {h : StackIpHost R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit}
    {hdr : layer.Header (fictionet_interface_packets.Frame U32)}
    (hBoot : IsBootstrapBroadcastRequest req)
    (hh : fictionet_layer_ip.Host.header_for (ipMem R MB) h req = ok (.Now hdr)) :
    req.initializing = true ∧ req.protocol = fictionet_layer_ip.UDP ∧
    hdr.requested.next_hop = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX) ∧
    core.num.U32.from_be_bytes (core.num.U32.to_be_bytes core.num.U32.MAX) = core.num.U32.MAX := by
  obtain ⟨s, d, hSrc, hDst, hZero, hMax⟩ := hBoot
  have hRound : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes core.num.U32.MAX) =
      core.num.U32.MAX := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val, IpLayerWire.u32_to_be_bytes_wire,
      IpLayerWire.beNat_natBytes]
    exact Nat.mod_eq_of_lt (by decide)
  unfold fictionet_layer_ip.Host.header_for at hh; simp only [hDst, hSrc] at hh
  obtain ⟨⟨_, _, _⟩, -, hh⟩ := Library.bind_ok_inv hh; simp only [Std.uncurry_apply_pair] at hh
  rcases if_ok_cases hh with hh | hh
  · simp only [ok.injEq] at hh; cases hh
  · simp only [lift, Std.bind_ok, hZero, hMax] at hh
    obtain ⟨sh0, hsh0, hh⟩ := Library.bind_ok_inv hh
    have hsh0_eq : sh0 = 0#u32 := by
      have hspec := UScalar.ShiftRight_IScalar_spec (x := 0#u32) (y := 24#i32) (by decide) (by decide)
      rw [hsh0, Std.WP.spec_ok] at hspec; exact UScalar.eq_of_val_eq (by simpa using hspec.1)
    subst hsh0_eq; simp only [↓reduceIte] at hh
    unfold fictionet_layer_ip.initialization4 at hh
    simp only [Std.bind_ok, decide_true, Bool.and_true] at hh
    split at hh
    · rename_i hInit; simp only [Bool.and_eq_true, decide_eq_true_eq] at hInit
      obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
      rcases if_ok_cases hh with hh | hh
      · simp only [ok.injEq] at hh; cases hh
      · obtain ⟨⟨_, hop⟩, hhopPair, hh⟩ := Library.bind_ok_inv hh
        simp only [Std.uncurry_apply_pair] at hh
        have hHopEq : hop = some core.num.U32.MAX := by
          obtain ⟨hop1, hnh, hhopPair⟩ := Library.bind_ok_inv hhopPair
          unfold fictionet_layer_ip.Host.next_hop4_for_at at hnh
          obtain ⟨bDir, hbDir, hnh⟩ := Library.bind_ok_inv hnh
          unfold fictionet_layer_ip.Host.is_direct4 at hbDir
          iterate 3 obtain ⟨_, -, hbDir⟩ := Library.bind_ok_inv hbDir
          simp only [decide_true, Bool.or_true, Bool.true_or, ↓reduceIte, ok.injEq] at hbDir
          subst hbDir
          simp only [↓reduceIte, ok.injEq] at hnh
          subst hnh
          exact (Library.ok_pair_inj hhopPair).2.symm
        subst hHopEq
        obtain ⟨hop1, hmap, hh⟩ := Library.bind_ok_inv hh
        unfold addresses.Address.v4 at hmap
        simp only [lift, Std.bind_ok, ok.injEq] at hmap
        subst hmap
        exact ⟨hInit.1, hInit.2, (Option.some.inj (header4_preserves_next_hop hh)).symm, hRound⟩
    · simp only [ok.injEq] at hh; cases hh

/-! ## Section 2: Exact native `.Sent` UDP operation decomposition -/

/-- Exact lower-layer operation trace of a native `InterfaceOf.udp_step` returning
`.Sent`, indexed by the emitted IP request and preserving Link requests, resolved
MACs, slices, and intermediate Link state across Bare IP and Ethernet media. -/
inductive UdpSentLowerOps (isIp : Bool) (before after : Stack R MB) :
    fictionet_interface_datagrams.IpSend U32 Unit → Prop where
  | bareIpShort (hIsIp : isIp = true) (plan : tx.IpPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (hHeader : tx.Stack.tx_ip_header { before with turn := .Second } plan.request = ok (.Now ipHdr))
      (hLink : after.link = before.link) (hIp : after.ip = before.ip)
      (hDue : after.link_due = before.link_due) (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.request
  | bareIpWrap (hIsIp : isIp = true) (plan : tx.IpPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (hHeader : tx.Stack.tx_ip_header { before with turn := .Second } plan.request = ok (.Now ipHdr))
      (sIn sOut : Slice U8)
      (hWrap : (ipLayer R MB).wrap before.ip before.last_now plan.request sIn = ok (after.ip, sOut))
      (hLink : after.link = before.link) (hDue : after.link_due = before.link_due)
      (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.request
  | ethShort (hIsIp : isIp = false) (plan : tx.EthPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (hHeader : fictionet_layer_ip.Host.header_for (ipMem R MB) before.ip.host plan.ip_request =
        ok (.Now ipHdr))
      (hReq : plan.link_request = ipHdr.requested)
      (hSendTo : fictionet_layer_link.Link.send_to linkMem before.link plan.link_request =
        ok (.Now plan.mac, after.link))
      (hIp : after.ip = before.ip) (hDue : after.link_due = before.link_due)
      (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.ip_request
  | ethV4 (hIsIp : isIp = false) (plan : tx.EthPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (nh : Std.Array U8 4#usize)
      (hHeader : fictionet_layer_ip.Host.header_for (ipMem R MB) before.ip.host plan.ip_request =
        ok (.Now ipHdr))
      (hReq : plan.link_request = ipHdr.requested) (hHop : plan.link_request.next_hop = .V4 nh)
      (hSendTo : fictionet_layer_link.Link.send_to linkMem before.link plan.link_request =
        ok (.Now plan.mac, after.link))
      (sIpIn sIpOut : Slice U8)
      (hWrap : (ipLayer R MB).wrap before.ip before.last_now plan.ip_request sIpIn =
        ok (after.ip, sIpOut))
      (sLinkIn sLinkOut : Slice U8)
      (hLinkWrap : fictionet_layer_link.Link.wrap_resolved linkMem after.link before.last_now
        plan.link_request plan.mac sLinkIn = ok (after.link, sLinkOut))
      (hDue : after.link_due = before.link_due) (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.ip_request
  | ethV6 (hIsIp : isIp = false) (plan : tx.EthPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (nh : Std.Array U8 16#usize) (linkMid linkWrap : StackDriven.LinkState) (stSync : Stack R MB)
      (hHeader : fictionet_layer_ip.Host.header_for (ipMem R MB) before.ip.host plan.ip_request =
        ok (.Now ipHdr))
      (hReq : plan.link_request = ipHdr.requested) (hHop : plan.link_request.next_hop = .V6 nh)
      (hSendTo : fictionet_layer_link.Link.send_to linkMem before.link plan.link_request =
        ok (.Now plan.mac, linkMid))
      (sIpIn sIpOut : Slice U8)
      (hWrap : (ipLayer R MB).wrap before.ip before.last_now plan.ip_request sIpIn =
        ok (after.ip, sIpOut))
      (sLinkIn sLinkOut : Slice U8)
      (hLinkWrap : fictionet_layer_link.Link.wrap_resolved linkMem linkMid before.last_now
        plan.link_request plan.mac sLinkIn = ok (linkWrap, sLinkOut))
      (hSync : Stack.sync_link_due { before with turn := .Second, link := linkWrap, ip := after.ip } =
        ok stSync)
      (hLink : after.link = linkWrap) (hDue : after.link_due = stSync.link_due)
      (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.ip_request

/-- A successful bare UDP step supplies its actual transport offer, header,
grant, emitted frame, and device writeback. -/
theorem udp_ip_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (total : Usize) (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.Second }
      let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header staged unit.requested = ok (.Now header) ∧
      header.len + unit.len = ok total ∧
      iface.egress.lent driver dev ts total = ok (some grant, back) ∧
      tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.udp.udp, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, sentRun, step⟩ := Library.bind_ok_inv step
    cases sent with
    | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq,
        Prod.mk.injEq] at step; cases step.1
    | true =>
      simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, rfl, rfl, rfl⟩ := step
      unfold tx.Stack.prepare_udp_ip at ranPrepare
      obtain ⟨⟨found, next⟩, udpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      cases found with
      | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | some unit =>
        obtain ⟨answer, fastHeader, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        cases answer with
        | Later =>
          iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Never _ =>
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Now header =>
          obtain ⟨total, size, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
          obtain ⟨planEq, rfl, rfl⟩ := ranPrepare
          cases planEq
          unfold iface.egress.InterfaceOf.send_udp_ip at sentRun
          obtain ⟨⟨loan, back⟩, lent, sentRun⟩ := Library.bind_ok_inv sentRun
          cases loan with
          | none => cases (Prod.mk.inj (Library.ok_inj sentRun)).1
          | some grant =>
            obtain ⟨⟨_, _, frame⟩, emitted, sentRun⟩ := Library.bind_ok_inv sentRun
            obtain ⟨_, wire, sentRun⟩ := Library.bind_ok_inv sentRun
            simp only [ok.injEq, Prod.mk.injEq] at sentRun
            obtain ⟨_, rfl, rfl, rfl⟩ := sentRun
            exact ⟨unit, header, total, next, grant, frame, back, udpOffer, fastHeader,
              size, lent, emitted, wire, rfl, rfl⟩

/-- A successful Ethernet UDP step exposes the prepared neighbour, lengths
including the padding minimum, exact device grant and emitted frame. -/
theorem udp_eth_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (link : StackDriven.LinkState) (mac : Std.Array U8 6#usize) (offset total : Usize)
      (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.Second, link }
      let plan : tx.EthPlan := ⟨offset, total, if total < fictionet_layer_link.MIN_FRAME
        then fictionet_layer_link.MIN_FRAME else total, mac, unit.requested, header.requested⟩
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared) ∧
      (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      fictionet_layer_link.Link.send_to linkMem s.stack.link header.requested = ok (.Now mac, link) ∧
      fictionet_layer_link.HEADER + header.len = ok offset ∧ offset + unit.len = ok total ∧
      iface.egress.lent driver dev ts plan.frame_len = ok (some grant, back) ∧
      tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.udp.udp, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨packet, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases packet with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, sentRun, step⟩ := Library.bind_ok_inv step
    cases sent with
    | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq,
        Prod.mk.injEq] at step; cases step.1
    | true =>
      simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, rfl, rfl, rfl⟩ := step
      unfold tx.Stack.prepare_udp_eth at ranPrepare
      obtain ⟨⟨found, next⟩, udpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      cases found with
      | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | some unit =>
        simp only [uncurry_apply_pair] at ranPrepare
        unfold tx.Stack.prepare_udp_eth_unit at ranPrepare
        obtain ⟨⟨answer, ip⟩, ipHeader, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        have ipEq := ip_header_eq_self ipHeader
        subst ip
        cases answer with
        | Later =>
          iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Never _ =>
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Now header =>
          obtain ⟨⟨sendTo, link⟩, sentTo, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases sendTo with
          | Later =>
            obtain ⟨⟨_, _⟩, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Never _ =>
            iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Now mac =>
            obtain ⟨offset, headerSize, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            obtain ⟨total, packetSize, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            have matched : (plan, staged, prepared) =
                (⟨offset, total, if total < fictionet_layer_link.MIN_FRAME
                    then fictionet_layer_link.MIN_FRAME else total, mac, unit.requested, header.requested⟩,
                  { s.stack with turn := .Second, link }, next) := by
              by_cases padded : total < fictionet_layer_link.MIN_FRAME
              · simp only [padded, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare ⊢
                exact ⟨tx.UdpEthStep.Emit.inj ranPrepare.1.symm, ranPrepare.2.1.symm, ranPrepare.2.2.symm⟩
              · simp only [padded, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare ⊢
                exact ⟨tx.UdpEthStep.Emit.inj ranPrepare.1.symm, ranPrepare.2.1.symm, ranPrepare.2.2.symm⟩
            simp only [Prod.mk.injEq] at matched
            obtain ⟨planEq, stackEq, hostEq⟩ := matched
            subst plan
            subst staged
            subst prepared
            unfold iface.egress.InterfaceOf.send_udp_eth at sentRun
            obtain ⟨⟨loan, back⟩, lent, sentRun⟩ := Library.bind_ok_inv sentRun
            cases loan with
            | none => cases (Prod.mk.inj (Library.ok_inj sentRun)).1
            | some grant =>
              obtain ⟨⟨_, _, frame⟩, emitted, sentRun⟩ := Library.bind_ok_inv sentRun
              obtain ⟨_, wire, sentRun⟩ := Library.bind_ok_inv sentRun
              simp only [ok.injEq, Prod.mk.injEq] at sentRun
              obtain ⟨_, rfl, rfl, rfl⟩ := sentRun
              exact ⟨unit, header, link, mac, offset, total, next, grant, frame, back, udpOffer, ipHeader,
                sentTo, headerSize, packetSize, lent, emitted, wire, rfl, rfl⟩

/-- Every native `InterfaceOf.udp_step` returning `.Sent` decomposes into
`UdpSentLowerOps` for an emitted IP request and preserves `now`, `stack.last_now`,
and `ip.host.acquiring4`. -/
theorem udp_step_sent_lower_ops (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    (∃ req, UdpSentLowerOps isIp s.stack s'.stack req) ∧
    s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now ∧
    s'.stack.ip.host.acquiring4 = s.stack.ip.host.acquiring4 := by
  cases isIp with
  | true =>
    obtain ⟨unit, ipHdr, total, _, _, _, _, _, header, _, _, emitted, _, state, _⟩ :=
      udp_ip_step_sent_operations driver tcp udp step
    have clock := congrArg (fun point : iface.InterfaceOf R MB => point.now) state
    let plan : tx.IpPlan := ⟨ipHdr.len, total, unit.requested⟩
    unfold tx.Stack.emit_udp_ip at emitted
    dsimp only at emitted
    rcases if_ok_cases emitted with emitted | emitted
    · iterate 2 obtain ⟨⟨_, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
      obtain ⟨⟨input, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
      obtain ⟨⟨_, frame⟩, wrapped, emitted⟩ := Library.bind_ok_inv emitted
      have stack := (Prod.mk.inj (Library.ok_inj emitted)).1
      refine ⟨?_, clock, ?_, ?_⟩
      · rw [← stack]
        exact ⟨plan.request, .bareIpWrap rfl plan ipHdr header input frame wrapped rfl rfl rfl⟩
      · rw [← stack]
      · rw [← stack]
        exact ip_wrap_preserves_acquiring4 wrapped
    · have stack := (Prod.mk.inj (Library.ok_inj emitted)).1
      refine ⟨?_, clock, ?_, ?_⟩
      · rw [← stack]
        exact ⟨plan.request, .bareIpShort rfl plan ipHdr header rfl rfl rfl rfl⟩
      · rw [← stack]
      · rw [← stack]
  | false =>
    obtain ⟨unit, ipHdr, linkMid, mac, offset, total, _, grant, frame, _, _, ipHeader, hSendTo,
      _, _, _, hemit, _, state, _⟩ := udp_eth_step_sent_operations driver tcp udp step
    have clock := congrArg (fun point : iface.InterfaceOf R MB => point.now) state
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.stack.ip unit.requested = _ at ipHeader
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      at ipHeader
    obtain ⟨answer, hhdr, ipHeader⟩ := Library.bind_ok_inv ipHeader
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj ipHeader
    let plan : tx.EthPlan := ⟨offset, total, if total < fictionet_layer_link.MIN_FRAME
      then fictionet_layer_link.MIN_FRAME else total, mac, unit.requested, ipHdr.requested⟩
    change tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst
      { s.stack with turn := .Second, link := linkMid } _ plan grant = ok (s'.stack, set'.udp.udp, frame) at hemit
    generalize s'.stack = st3 at hemit ⊢
    unfold tx.Stack.emit_udp_eth at hemit; dsimp only at hemit
    rcases if_ok_cases hemit with hemit | hemit
    · iterate 2 (obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit)
      obtain ⟨⟨sIpIn, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨ip1, sIpOut⟩, hwrap, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨sLinkIn, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨linkWrap, sLinkOut⟩, hLinkWrap, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨_, bV6⟩, hMatch, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨stSync, hSyncBranch, hemit⟩ := Library.bind_ok_inv hemit
      have hFinal : st3 = { stSync with turn := .First } := by
        rcases if_ok_cases hemit with hemit | hemit
        · obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [ok.injEq, Prod.mk.injEq] at hemit
          exact hemit.1.symm
        · simp only [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
      subst hFinal
      cases hHop : plan.link_request.next_hop with
      | V4 nh =>
        simp only [hHop, ok.injEq, Prod.mk.injEq] at hMatch; obtain ⟨-, rfl⟩ := hMatch
        simp only [Bool.false_eq_true, ↓reduceIte] at hSyncBranch
        have hLwEq : linkWrap = linkMid := link_wrap_resolved_v4_eq_self hHop hLinkWrap
        subst hLwEq; cases Library.ok_inj hSyncBranch
        exact ⟨⟨plan.ip_request, .ethV4 rfl plan ipHdr nh hhdr rfl hHop hSendTo
          sIpIn sIpOut hwrap sLinkIn sLinkOut hLinkWrap rfl rfl⟩, clock, rfl,
          ip_wrap_preserves_acquiring4 hwrap⟩
      | V6 nh =>
        simp only [hHop, ok.injEq, Prod.mk.injEq] at hMatch; obtain ⟨-, rfl⟩ := hMatch
        simp only [↓reduceIte] at hSyncBranch
        have hSyncFields : stSync.link = linkWrap ∧ stSync.ip = ip1 ∧
            stSync.last_now = s.stack.last_now := by
          rw [StackEffect.sync_link_due_eq] at hSyncBranch
          rcases if_ok_cases hSyncBranch with hS | hS <;>
          · cases Library.ok_inj hS; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hSL, hSI, hSN⟩ := hSyncFields
        refine ⟨⟨plan.ip_request, .ethV6 rfl plan ipHdr nh linkMid linkWrap stSync hhdr
          rfl hHop hSendTo sIpIn sIpOut ?_ sLinkIn sLinkOut hLinkWrap ?_ hSL rfl hSN⟩,
          clock, hSN, ?_⟩
        · simpa only [hSI] using hwrap
        · simpa only [hSI] using hSyncBranch
        · rw [hSI]; exact ip_wrap_preserves_acquiring4 hwrap
    · simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -, -⟩ := hemit
      exact ⟨⟨plan.ip_request, .ethShort rfl plan ipHdr hhdr rfl hSendTo rfl rfl rfl⟩,
        clock, rfl, rfl⟩

/-- Any `.Sent` UDP step whose emitted IP request has an IPv4 destination never
enters the Ethernet IPv6 branch, preserving `link_due` unconditionally. -/
theorem udp_sent_v4_never_ethV6 {isIp : Bool} {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {d : Std.Array U8 4#usize}
    (ops : UdpSentLowerOps isIp before after req) (hDst : req.destination = .V4 d) :
    after.link_due = before.link_due ∧
    (after.link = before.link ∨
      ∃ (lReq : fictionet_interface_packets.Frame U32) (mac : Std.Array U8 6#usize)
        (nh : Std.Array U8 4#usize),
        lReq.next_hop = .V4 nh ∧
        fictionet_layer_link.Link.send_to linkMem before.link lReq = ok (.Now mac, after.link)) ∧
    (after.ip = before.ip ∨
      ∃ sIn sOut, (ipLayer R MB).wrap before.ip before.last_now req sIn = ok (after.ip, sOut)) := by
  cases ops with
  | bareIpShort _ _ _ _ hLink hIp hDue _ => exact ⟨hDue, Or.inl hLink, Or.inl hIp⟩
  | bareIpWrap _ _ _ _ sIn sOut hWrap hLink hDue _ => exact ⟨hDue, Or.inl hLink, Or.inr ⟨sIn, sOut, hWrap⟩⟩
  | ethShort _ plan _ hHeader hLinkReq hSendTo hIp hDue _ =>
    obtain ⟨-, ⟨nh, hNh⟩⟩ := header_for_v4_next_hop_v4 hDst hHeader
    rw [← hLinkReq] at hNh
    exact ⟨hDue, Or.inr ⟨plan.link_request, plan.mac, nh, hNh, hSendTo⟩, Or.inl hIp⟩
  | ethV4 _ plan _ nh _ _ hHop hSendTo sIpIn sIpOut hWrap _ _ _ hDue _ =>
    exact ⟨hDue, Or.inr ⟨plan.link_request, plan.mac, nh, hHop, hSendTo⟩, Or.inr ⟨sIpIn, sIpOut, hWrap⟩⟩
  | ethV6 _ _ _ _ _ _ _ hHeader hLinkReq hHop _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨-, ⟨nh4, hNh4⟩⟩ := header_for_v4_next_hop_v4 hDst hHeader
    rw [← hLinkReq, hHop] at hNh4; cases hNh4

/-- Scoped strictly to an actual zero-source (`0.0.0.0`), IPv4-broadcast
(`255.255.255.255`) packet plan emitted by a native `.Sent` UDP step: derives
`initializing = true` and `protocol = UDP`, proves `link_due` is unchanged, and on
Ethernet with `cached_link = none` proves `after.link = before.link` identically. -/
theorem udp_sent_bootstrap_broadcast_plan_frame {isIp : Bool} {before after : Stack R MB}
    {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (ops : UdpSentLowerOps isIp before after req) (hBoot : IsBootstrapBroadcastRequest req) :
    req.initializing = true ∧ req.protocol = fictionet_layer_ip.UDP ∧
    after.link_due = before.link_due ∧
    (after.link = before.link ∨
      ∃ (lReq : fictionet_interface_packets.Frame U32) (mac : Std.Array U8 6#usize),
        lReq.next_hop = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX) ∧
        fictionet_layer_link.Link.send_to linkMem before.link lReq = ok (.Now mac, after.link)) ∧
    (before.link.medium = .Ethernet →
      fictionet_layer_link.Link.cached_link linkMem before.link core.num.U32.MAX before.link.now =
        ok none → after.link = before.link) ∧
    (after.ip = before.ip ∨
      ∃ sIn sOut, (ipLayer R MB).wrap before.ip before.last_now req sIn = ok (after.ip, sOut)) := by
  have hTxIpHdr : ∀ {hdr},
      tx.Stack.tx_ip_header { before with turn := .Second } req = ok (.Now hdr) →
      fictionet_layer_ip.Host.header_for (ipMem R MB) before.ip.host { req with options := () } =
        ok (.Now hdr) := by
    intro hdr htx; unfold tx.Stack.tx_ip_header at htx
    obtain ⟨carried, -, htx⟩ := Library.bind_ok_inv htx
    obtain ⟨ans, hans, htx⟩ := Library.bind_ok_inv htx
    cases carried with
    | true => simp only [↓reduceIte, ok.injEq] at htx; cases htx; exact hans
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htx
      obtain ⟨b, hb, htx⟩ := Library.bind_ok_inv htx
      cases ans <;> (cases Library.ok_inj hb; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at htx; cases htx)
  cases ops with
  | bareIpShort _ _ _ hHeader hLink hIp hDue _ =>
    obtain ⟨hInit, hProto, -, -⟩ := header_for_bootstrap_broadcast_plan hBoot (hTxIpHdr hHeader)
    exact ⟨hInit, hProto, hDue, Or.inl hLink, fun _ _ => hLink, Or.inl hIp⟩
  | bareIpWrap _ _ _ hHeader sIn sOut hWrap hLink hDue _ =>
    obtain ⟨hInit, hProto, -, -⟩ := header_for_bootstrap_broadcast_plan hBoot (hTxIpHdr hHeader)
    exact ⟨hInit, hProto, hDue, Or.inl hLink, fun _ _ => hLink, Or.inr ⟨sIn, sOut, hWrap⟩⟩
  | ethShort _ plan _ hHeader hLinkReq hSendTo hIp hDue _ =>
    obtain ⟨hInit, hProto, hHop, hRound⟩ := header_for_bootstrap_broadcast_plan hBoot hHeader
    rw [← hLinkReq] at hHop
    exact ⟨hInit, hProto, hDue, Or.inr ⟨plan.link_request, plan.mac, hHop, hSendTo⟩,
      fun hMed hNoCache => (link_send_to_broadcast_eq_self hMed hHop hRound hNoCache hSendTo).2, Or.inl hIp⟩
  | ethV4 _ plan _ _ hHeader hLinkReq _ hSendTo sIpIn sIpOut hWrap _ _ _ hDue _ =>
    obtain ⟨hInit, hProto, hHop, hRound⟩ := header_for_bootstrap_broadcast_plan hBoot hHeader
    rw [← hLinkReq] at hHop
    exact ⟨hInit, hProto, hDue, Or.inr ⟨plan.link_request, plan.mac, hHop, hSendTo⟩,
      fun hMed hNoCache => (link_send_to_broadcast_eq_self hMed hHop hRound hNoCache hSendTo).2,
      Or.inr ⟨sIpIn, sIpOut, hWrap⟩⟩
  | ethV6 _ _ _ _ _ _ _ hHeader hLinkReq hHop _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨-, -, hHop4, -⟩ := header_for_bootstrap_broadcast_plan hBoot hHeader
    rw [← hLinkReq, hHop] at hHop4; cases hHop4

#print axioms udp_ip_step_sent_operations
#print axioms udp_eth_step_sent_operations

end OperationLeaves

end StackGlue.Poll
