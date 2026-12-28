import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import IpLayer.Top.Error4.Whole
import IpLayer.Top.Routed.PathsHop

/-! Ordered ICMPv4 Time Exceeded outcome
classification, and selected-row `.Never .NoRoute` operative header readback. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedIpv4RouteOrderEffects

variable {R MB : Usize}

/-- Three-way native IPv4 Time Exceeded send classification under deterministic
ordered routing: ring saturation, selected-row hop refusal, and queued reply
emission with exact bytes and ordered first hop. `data` is the part of the quote
`quote` that the MTU has room for. -/
inductive OrderedTimeExceededOutcome
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (quote data : Slice U8) (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  | ringFull (empty : owe = []) (sameLen : h'.icmp.len = s.host.icmp.len)
      (full : s.host.icmp.len.val = s.host.icmp.count.val)
  | hopRefused (empty : owe = []) (sameLen : h'.icmp.len = s.host.icmp.len)
      (selected : Option U32)
      (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 to_ s.host.now = ok selected)
      (ordered : OrderedRoute4Match r4 to_.bv s.host.now.val selected)
      (noHop : hop4Routed c e4 s.host.redirect4_router (redirOf s.host) selected from_ to_ 0#u8 = none)
      (noOrderedFirstHop : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
        ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val
          ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ hop)
  | queued (selected : Option U32) (nh : U32) (f : StackBoundary.Frame) (out : Ipv4Datagram)
      (single : owe = [f]) (incLen : h'.icmp.len.val = s.host.icmp.len.val + 1)
      (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 to_ s.host.now = ok selected)
      (ordered : OrderedRoute4Match r4 to_.bv s.host.now.val selected)
      (hopEq : hop4Routed c e4 s.host.redirect4_router (redirOf s.host) selected from_ to_ 0#u8 = some nh)
      (orderedFirstHop : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
        OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val
          ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ (natBytes 4 nh.val))
      (frameHop : f.nextHop = natBytes 4 nh.val)
      (frameLen : f.bytes.length = 28 + data.length) (frameTos : f.tos = 0)
      (carries : IpLayerTop.CarriesCut c.mtu.val quote out f) (whole : Ipv4Whole out)
      (srcEq : out.header.src = from_.bv) (dstEq : out.header.dst = to_.bv)
      (encodes : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload)

private theorem icmp_slot_back_keeps
    {q : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {o : Option (Slice U8)}
    {back : Option (Slice U8) → icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    (h : icmp.Icmp.slot (ipMem R MB) q = ok (o, back)) :
    ∀ x, (back x).len = q.len ∧ (back x).start = q.start ∧ (back x).count = q.count ∧ (back x).queue = q.queue := by
  unfold icmp.Icmp.slot at h
  obtain ⟨at_, _, h⟩ := Library.bind_ok_inv h
  change ite _ _ _ = _ at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro _; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem icmp_push_tail_hop
    {q q' : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {len : Usize} {hop : fictionet_core.addresses.Address}
    (h : icmp.Icmp.push (ipMem R MB) q len hop = ok q')
    (hinc : q'.len.val = q.len.val + 1)
    (hstart : q.start.val < q.count.val) (hlen : q.len.val < q.count.val)
    (hhalf : q.count.val + q.count.val ≤ Usize.max) (hroom : q.count.val ≤ 4) :
    q'.start = q.start ∧ q'.count = q.count ∧
      q'.queue.val[(q.start.val + q.len.val) % q.count.val]? = some ⟨len, hop⟩ := by
  unfold icmp.Icmp.push at h
  obtain ⟨at_, hnext, h⟩ := Library.bind_ok_inv h
  change ite _ _ _ = _ at h
  split at h
  · have := Result.ok_injective h; subst this; omega
  · have hat_eq : at_.val = (q.start.val + q.len.val) % q.count.val := by
      unfold icmp.Icmp.next at hnext
      have hnge : ¬ (q.len ≥ q.count) := by scalar_tac
      simp only [hnge, ↓reduceIte] at hnext
      obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := q.len) (by omega))
      rw [hsum, bind_ok] at hnext
      by_cases hge : sum ≥ q.count
      · simp only [hge, ↓reduceIte] at hnext
        obtain ⟨diff, hdiff, hdiffv⟩ := ok_of_spec (Usize.sub_spec (x := sum) (y := q.count) (by scalar_tac))
        have hd : diff = at_ := Result.ok_injective (hdiff.symm.trans hnext)
        subst hd
        have hlt2 : q.start.val + q.len.val < q.count.val + q.count.val := by omega
        have hge2 : q.count.val ≤ q.start.val + q.len.val := by scalar_tac
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [hge, ↓reduceIte, ok.injEq] at hnext
        subst hnext
        rw [Nat.mod_eq_of_lt (by scalar_tac)]
        exact hsumv
    obtain ⟨⟨sl, as_mut_back⟩, hmut, h⟩ := Library.bind_ok_inv h
    obtain ⟨sl1, hupd, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
    have hq' : q' = { q with queue := as_mut_back sl1, len := i1 } := (Result.ok_injective h).symm
    subst hq'
    have hmut_rfl : (ipMem R MB).coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue =
        ok (q.queue.to_slice, fun s' => Array.from_slice q.queue s') := rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hmut_rfl.symm.trans hmut))
    have hat_lt : at_.val < q.queue.to_slice.length := by
      have hlen4 : q.queue.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice, q.queue.property]
      have : at_.val < q.count.val := by rw [hat_eq]; exact Nat.mod_lt _ (by omega)
      omega
    obtain ⟨sl1', hupd', hval1⟩ := ok_of_spec
      (Slice.update_spec q.queue.to_slice at_ ⟨len, hop⟩ hat_lt)
    have hsl1 : sl1 = sl1' := Result.ok_injective (hupd.symm.trans hupd')
    subst hsl1
    have hfrom : (Array.from_slice q.queue sl1).val = sl1.val := by
      unfold Array.from_slice
      have hsz : sl1.val.length = (4#usize).val := by
        rw [hval1, Slice.set_val_eq, List.length_set, Array.val_to_slice]; exact q.queue.property
      simp [hsz]
    refine ⟨rfl, rfl, ?_⟩
    show (Array.from_slice q.queue sl1).val[(q.start.val + q.len.val) % q.count.val]? = some ⟨len, hop⟩
    rw [hfrom, hval1, Slice.set_val_eq, ← hat_eq, List.getElem?_set_self (by simpa [Slice.length] using hat_lt)]

/-- Exact ordered classification of native `v4.send` for ICMPv4 Time Exceeded
on `IpNativeEvolvedInv` (ZERO `Routes4NoBcastTie`): distinguishes
ring saturation, selected-row hop refusal, and queued reply frames
while preserving exact bytes and owed-frame count. -/
theorem native_v4_send_time_exceeded_ordered_outcome
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (quote data : Slice U8) (sent : IpLayerTop.QuoteSent c.mtu.val quote data)
    (fits : 28 + data.length ≤ c.mtu.val)
    (hquote_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
      v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val))
    (own : OwnSource4 (ipMem R MB) s.host from_) :
    ∃ h' owe,
      v4.send (ipMem R MB) s.host (from_, to_) (.V4TimeExceeded 1#u8) data = ok h' ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
      OrderedTimeExceededOutcome c e4 e6 r4 r6 g4 g6 s q from_ to_ quote data h' owe := by
  obtain ⟨h', owe, post⟩ := native_v4_send_time_exceeded_spec hinv from_ to_ quote data sent fits hquote_ok own
  obtain ⟨selected, tableRun, hord, nhRun⟩ :=
    ipNative_next_hop4_at_ordered_lookup hinv from_ to_ 0#u8 s.host.now own
  have hRedirUsable := redirUnicast_of_host hinv.redirGateway
  refine ⟨h', owe, post.run, post.inv, ?_⟩
  rcases post.outcome with ⟨rfl, hnh_none | hfull⟩ |
    ⟨nh, f, out, rfl, _, hfnh, hflen, hftos, hcar, hwh, _, _, _, hsrc, hdst, henc⟩
  · have hsame : h'.icmp.len = s.host.icmp.len := by
      apply UScalar.eq_of_val_eq
      have h1 := post.inv.owed.frames_len; have h0 := hinv.owed.frames_len
      simp only [List.append_nil] at h1; omega
    have hhopNone : hop4Routed c e4 s.host.redirect4_router (redirOf s.host) selected from_ to_ 0#u8 = none :=
      Library.ok_inj (nhRun.symm.trans hnh_none)
    refine .hopRefused rfl hsame selected tableRun hord hhopNone fun noStale ⟨hop, first⟩ => ?_
    obtain ⟨_, some_, _⟩ :=
      (routed_orderedFirstHopWithStatic_iff_orderedHop4 (tos := 0#u8) hinv.paths hRedirUsable noStale hord).mp first
    exact nomatch hhopNone.symm.trans some_
  · have hsame : h'.icmp.len = s.host.icmp.len := by
      apply UScalar.eq_of_val_eq
      have h1 := post.inv.owed.frames_len; have h0 := hinv.owed.frames_len
      simp only [List.append_nil] at h1; omega
    exact .ringFull rfl hsame hfull
  · have hinc : h'.icmp.len.val = s.host.icmp.len.val + 1 := by
      have h1 := post.inv.owed.frames_len; have h0 := hinv.owed.frames_len
      simp only [List.length_append, List.length_singleton] at h1; omega
    have hhopSome : hop4Routed c e4 s.host.redirect4_router (redirOf s.host) selected from_ to_ 0#u8 = some nh := by
      have hsame_hop : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok (some nh) := by
        cases hres : hop4Routed c e4 s.host.redirect4_router (redirOf s.host) selected from_ to_ 0#u8 with
        | none =>
          exfalso
          have hnhNone : Host.next_hop4_for (ipMem R MB) s.host from_ to_ 0#u8 = ok none := by
            unfold Host.next_hop4_for; rw [nhRun, hres, bind_ok]
          have hrun_check := post.run
          unfold v4.send at hrun_check
          obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          change ite _ _ _ = _ at hrun_check
          split at hrun_check
          · have hh := (Result.ok_injective hrun_check).symm; rw [hh] at hinc; omega
          · rw [hnhNone, bind_ok] at hrun_check
            have hh := (Result.ok_injective hrun_check).symm; rw [hh] at hinc; omega
        | some nh' =>
          have hnh' : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok (some nh') := by
            rw [nhRun, hres]
          have hnh4 : Host.next_hop4_for (ipMem R MB) s.host from_ to_ 0#u8 =
              ok (some (.V4 (core.num.U32.to_be_bytes nh'))) := by
            unfold Host.next_hop4_for; rw [hnh', bind_ok]; simp [(addrOf_v4 nh').1]
          have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by
            have := post.inv.owed.len_le; dsimp only at this; rw [post.icmp_count_eq] at this; omega
          have hrun_check := post.run
          unfold v4.send at hrun_check
          obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          obtain ⟨len0, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          change ite _ _ _ = _ at hrun_check
          split at hrun_check
          · have hh := (Result.ok_injective hrun_check).symm; rw [hh] at hinc; omega
          · rw [hnh4, bind_ok] at hrun_check
            obtain ⟨⟨o1, slot_back⟩, hslot, hrun_check⟩ := Library.bind_ok_inv hrun_check
            have hbk := icmp_slot_back_keeps hslot
            cases o1 with
            | none =>
              have hh := (Result.ok_injective hrun_check).symm
              rw [hh] at hinc; dsimp only at hinc; rw [(hbk none).1] at hinc; omega
            | some place =>
              dsimp only at hrun_check
              change ite _ _ _ = _ at hrun_check
              split at hrun_check
              · have hh := (Result.ok_injective hrun_check).symm
                rw [hh] at hinc; dsimp only at hinc; rw [(hbk (some place)).1] at hinc; omega
              · obtain ⟨⟨_, index_mut_back⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                change ite _ _ _ = _ at hrun_check
                split at hrun_check
                · obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                  obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                  obtain ⟨⟨_, out4⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                  change ite _ _ _ = _ at hrun_check
                  split at hrun_check
                  · obtain ⟨i4, hpush, hret⟩ := Library.bind_ok_inv hrun_check
                    have hh := Result.ok_injective hret
                    subst hh
                    have hbk1 := hbk (some (index_mut_back out4))
                    have hroom4 : s.host.icmp.count.val ≤ 4 := by
                      obtain ⟨ms0, _, hsl0⟩ := hinv.owed.slices
                      have hms0 : s.host.icmp.queue.to_slice = ms0 := Result.ok_injective hsl0.queue_ref
                      have hr0 := hsl0.message_room
                      rw [← hms0] at hr0
                      simpa [Slice.length, Array.val_to_slice, s.host.icmp.queue.property] using hr0
                    obtain ⟨hst4, hcnt4, hslot4⟩ := icmp_push_tail_hop hpush
                      (by dsimp only at hinc; rw [hbk1.1]; exact hinc)
                      (by rw [hbk1.2.1, hbk1.2.2.1]; exact hinv.owed.start_lt)
                      (by rw [hbk1.1, hbk1.2.2.1]; exact hlt_c)
                      (by rw [hbk1.2.2.1]; exact hinv.icmpCountHalf)
                      (by rw [hbk1.2.2.1]; exact hroom4)
                    rw [hbk1.1, hbk1.2.1, hbk1.2.2.1] at hslot4
                    rw [hbk1.2.1] at hst4
                    rw [hbk1.2.2.1] at hcnt4
                    obtain ⟨ms1, bs1, hsl1⟩ := post.inv.owed.slices
                    have hms1 : i4.queue.to_slice = ms1 := Result.ok_injective hsl1.queue_ref
                    subst hms1
                    obtain ⟨m1, hm1, _, hf1⟩ := hsl1.slots q.owed.length (by simp)
                    have hqlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
                    rw [hqlen, hst4, hcnt4, Array.val_to_slice] at hm1
                    have hm_eq : m1 = ⟨len0, .V4 (core.num.U32.to_be_bytes nh')⟩ :=
                      Option.some.inj (hm1.symm.trans hslot4)
                    have hf_at : (q.owed ++ [f])[q.owed.length]'(by simp) = f := by simp
                    rw [hf_at, hm_eq] at hf1
                    have hnh_bytes : natBytes 4 nh.val = natBytes 4 nh'.val := by
                      have := congrArg StackBoundary.Frame.nextHop hf1
                      simpa [hfnh, frameAt, addrOf, u32_to_be_bytes_wire] using this
                    have hnh_eq : nh = nh' := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hnh_bytes)
                    subst hnh_eq; exact hnh'
                  · have hh := (Result.ok_injective hrun_check).symm
                    rw [hh] at hinc; dsimp only at hinc; rw [(hbk (some _)).1] at hinc; omega
                · have hh := (Result.ok_injective hrun_check).symm
                  rw [hh] at hinc; dsimp only at hinc; rw [(hbk (some _)).1] at hinc; omega
      exact Library.ok_inj (nhRun.symm.trans hsame_hop)
    exact .queued selected nh f out rfl hinc tableRun hord hhopSome
      (fun noStale => (routed_orderedFirstHopWithStatic_iff_orderedHop4 hinv.paths hRedirUsable noStale hord).mpr
        ⟨nh, hhopSome, rfl⟩)
      hfnh hflen hftos hcar hwh hsrc hdst henc

/-- Selected-row `.Never .NoRoute` operative refusal theorem (**ZERO
`Routes4NoBcastTie`**): given `r4 = [] ∨ NoStaleRoute4`, an IPv4 `.Never .NoRoute`
header decision yields both the exact ordered selection `OrderedRoute4Match` at
exact clock `s.host.now` and the full operative `IpNativeHeaderClause`. -/
theorem ipNativeEvolvedAt_header_noRoute_v4_ordered
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute)) :
    let dst32 := core.num.U32.from_be_bytes da
    ∃ selected : Option U32,
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst32 s.host.now = ok selected ∧
      OrderedRoute4Match r4 dst32.bv s.host.now.val selected ∧
      IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  set dst32 := core.num.U32.from_be_bytes da
  obtain ⟨selected, tableRun, hord⟩ :=
    lookup4_ordered_spec s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst32 s.host.now
  have rows : triedOrder (·.prefix_len) s.host.default4.val (s.host.routes4.to_slice.val.take s.host.routes4_len.val) = r4 := by
    simpa only [Array.val_to_slice, triedRoutes4, liveRoutes4] using atSt.inv.routes4Take
  rw [rows] at hord
  refine ⟨selected, tableRun, hord, ?_⟩
  apply ipNativeEvolvedAt_header_noRoute_v4 atSt destination header
  refine fun ⟨_, matched⟩ => .inl fun e found plain => ?_
  obtain ⟨rfl, -⟩ := atSt.inv.paths.plain4 noStale
    (by simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, destination]) found plain
  obtain ⟨_, inside, _⟩ := matched
  cases inside

end OrderedIpv4RouteOrderEffects

#print axioms native_v4_send_time_exceeded_ordered_outcome
#print axioms ipNativeEvolvedAt_header_noRoute_v4_ordered

end StackGlue.Poll
