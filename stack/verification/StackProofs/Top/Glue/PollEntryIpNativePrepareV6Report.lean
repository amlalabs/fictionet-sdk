import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed
import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.V6.EndSlot

/-! Native 3-piece `v6.report` specification for ICMPv6 Time Exceeded over
`IpNativeEvolvedInv` across the full `68..65535` device MTU range and arbitrary
live IPv6 static routes `r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareV6Report

variable {R MB : Usize}

private theorem step_bindE {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

private theorem and_step_bind {α β : Type} {P : Prop} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r ∧ P) : (do let y ← x; f y) = r ∧ P :=
  ⟨by rw [hx, bind_ok]; exact hf.1, hf.2⟩

private theorem bind_pair_ok_inv {α β γ : Type} {x : Result (α × β)} {f : α → β → Result γ} {c : γ}
    (h : (do let (a, b) ← x; f a b) = ok c) : ∃ a b, x = ok (a, b) ∧ f a b = ok c := by
  obtain ⟨⟨a, b⟩, hx, hf⟩ := Library.bind_ok_inv h; exact ⟨a, b, hx, hf⟩

private theorem and_step_bind_pair {α β γ : Type} {P : Prop} {x : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {r : Result γ}
    (hx : x = ok (a, b)) (hf : f a b = r ∧ P) : (do let (y, z) ← x; f y z) = r ∧ P :=
  ⟨by rw [hx, bind_ok]; exact hf.1, hf.2⟩

private theorem v6_send_restore_eq
    (host : StackHost R MB) (gw6 : U128) (to_ from_ : U128)
    (msg : fictionet_proto_ip.icmp.Message) (arr : Std.Array (Slice U8) 3#usize) (room : Usize)
    (hHop : Host.next_hop6 (ipMem R MB) host to_ =
      Host.next_hop6 (ipMem R MB)
        { host with config := { host.config with gateway6 := gw6 }, routes6_len := 0#usize } to_) :
    let model : StackHost R MB :=
      { host with config := { host.config with gateway6 := gw6 }, routes6_len := 0#usize }
    ∀ h_m', v6.send (ipMem R MB) model (to_, from_) msg arr room = ok h_m' →
      v6.send (ipMem R MB) host (to_, from_) msg arr room =
        ok { h_m' with config := host.config, routes6_len := host.routes6_len } ∧
      h_m'.routes4 = host.routes4 ∧ h_m'.routes6 = host.routes6 ∧ h_m'.last6_until = host.last6_until := by
  intro model h_m' hRun
  unfold v6.send at hRun ⊢
  obtain ⟨s0, hs0, hRun⟩ := Library.bind_ok_inv hRun
  refine and_step_bind hs0 ?_
  by_cases hg0 : Slice.len s0 > room
  · simp only [hg0, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hg0, ↓reduceIte] at hRun ⊢
    obtain ⟨s1, hs1, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hs1 ?_
    obtain ⟨rem1, hrem1, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hrem1 ?_
    by_cases hg1 : Slice.len s1 > rem1
    · simp only [hg1, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [hg1, ↓reduceIte] at hRun ⊢
      obtain ⟨s2, hs2, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hs2 ?_
      obtain ⟨rem1b, hrem1b, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hrem1b ?_
      obtain ⟨rem2, hrem2, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hrem2 ?_
      by_cases hg2 : Slice.len s2 > rem2
      · simp only [hg2, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hg2, ↓reduceIte] at hRun ⊢
        obtain ⟨i5, hi5, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hi5 ?_
        obtain ⟨at0, hat0, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hat0 ?_
        obtain ⟨at1, hat1, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hat1 ?_
        obtain ⟨lenU, hlenU, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hlenU ?_
        obtain ⟨hop, hhop, hRun⟩ := Library.bind_ok_inv hRun
        refine and_step_bind (hHop.trans hhop) ?_
        cases hop with
        | none => simp only [ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
        | some nh =>
          obtain ⟨placeOpt, back, hslot, hRun⟩ := bind_pair_ok_inv hRun
          refine and_step_bind_pair hslot ?_
          cases placeOpt with
          | none => simp only [ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
          | some place =>
            by_cases hgt : lenU > Slice.len place
            · simp only [hgt, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
            · simp only [hgt, ↓reduceIte] at hRun ⊢
              obtain ⟨out, b0, h0, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h0 ?_
              obtain ⟨i7, hi7, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hi7 ?_
              obtain ⟨s3, b1, h1, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h1 ?_
              obtain ⟨s4, h2, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind h2 ?_
              obtain ⟨i8, hi8, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hi8 ?_
              obtain ⟨i9, hi9, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hi9 ?_
              obtain ⟨s5, b2, h3, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h3 ?_
              obtain ⟨s6, h4, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind h4 ?_
              obtain ⟨i10, hi10, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind hi10 ?_
              obtain ⟨s7, b3, h5, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h5 ?_
              obtain ⟨s8, h6, hRun⟩ := Library.bind_ok_inv hRun; refine and_step_bind h6 ?_
              obtain ⟨s9, b4, h7, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h7 ?_
              obtain ⟨ok1, s10, h8, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h8 ?_
              cases ok1 with
              | Err _ => simp only [ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
              | Ok i22 =>
                dsimp only at hRun ⊢
                by_cases h8v : i22.val = 8
                · rw [h8v] at hRun ⊢
                  obtain ⟨s11, b5, h9, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h9 ?_
                  obtain ⟨ok2, s12, h10, hRun⟩ := bind_pair_ok_inv hRun; refine and_step_bind_pair h10 ?_
                  obtain ⟨ok3, out6, h11, hRun⟩ := bind_pair_ok_inv hRun
                  refine and_step_bind_pair (by rw [show host.config.hop_limit = model.config.hop_limit from rfl]; exact h11) ?_
                  cases ok3 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  | true =>
                    simp only [↓reduceIte] at hRun ⊢
                    obtain ⟨icmp', hpush, hRun⟩ := Library.bind_ok_inv hRun
                    refine and_step_bind hpush ?_
                    simp only [ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                · rcases i22 with ⟨bv_i22⟩
                  have hne8 : bv_i22.toNat ≠ 8 := h8v
                  change (match bv_i22.toNat with | 8 => _ | _ => _) = ok h_m' at hRun
                  rcases hn_c : bv_i22.toNat with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩
                  · exact absurd hn_c hne8
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Native 3-piece `v6.report` specification for ICMPv6 Time Exceeded (code 1,
`group := false`) across ALL `68..65535` MTUs and arbitrary live static routes `r6`. -/
theorem native_v6_report_time_exceeded_3
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (host : StackHost R MB) (q : Whole.State) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws (ipMem R MB)) (hcfg : host.config = c) (hok : NativeConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (howes : Owes (ipMem R MB) host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6) (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1) :
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    ∃ (h' : StackHost R MB) (owe : Option StackBoundary.Frame),
      v6.report (ipMem R MB) host now cast (Array.make 3#usize [inv0, inv1, inv2])
        { error := .V6TimeExceeded 1#u8, group := false } = ok h' ∧
      HostSameCore host h' ∧
      (h'.routes4 = host.routes4 ∧ h'.routes6 = host.routes6 ∧ h'.last6_until = host.last6_until) ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes (ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      ∀ f, owe = some f →
        v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
        v6IsMulticast (v6Src (wire inv0.val)) = false ∧
        (v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∧
        Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
        f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
        v6Dst f.bytes = v6Src (wire inv0.val) ∧
        Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6))
          (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
        ∃ pk x,
          x = .timeExceeded (1#u8).bv (fullInv.take 1232) ∧
          (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
          Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
          pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
          Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro fullInv
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  by_cases he6 : e6 = []
  · have hv6_0 : host.v6_len = 0#usize := UScalar.eq_of_val_eq (by
      have hlen := congrArg List.length hs6eq
      rw [he6, List.length_nil, List.length_take] at hlen
      have hs6_len : host.v6_len.val ≤ s6.val.length := hs6le
      rw [Nat.min_eq_left hs6_len] at hlen
      exact hlen)
    have hnv6 : ¬ (host.v6_len > 0#usize) := by rw [hv6_0]; decide
    let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
    have hfix_some : ∃ fixed, ofix = some fixed := by
      cases ofix with
      | none =>
        exfalso; rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, _, hne6⟩
        · rw [List.length_map] at hlt; simp only [Slice.length] at h40; omega
        · exact hne6 hv6
      | some fx => exact ⟨fx, rfl⟩
    obtain ⟨fixed, rfl⟩ := hfix_some
    obtain ⟨s120, hs120, _⟩ := ok_of_spec (show fixed.source >>> 120#i32 ⦃ r => r.val = fixed.source.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨d120, hd120, _⟩ := ok_of_spec (show fixed.destination >>> 120#i32 ⦃ r => r.val = fixed.destination.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨b_own, hown_ok, hown_val⟩ := ok_of_spec (own6_spec (ipMem R MB) host s6 hs6 hs6le fixed.destination)
    rw [hs6eq, he6] at hown_val
    have hown_f : b_own = false := by simpa using hown_val
    have hrun : v6.report (ipMem R MB) host now cast invoking { error := .V6TimeExceeded 1#u8, group := false } = ok host := by
      unfold v6.report
      refine step_bindE (rfl : Array.index_usize invoking 0#usize = ok inv0) ?_
      refine step_bindE hfix_ok ?_
      refine step_bindE (by unfold v6.multicast; exact step_bindE hs120 rfl) ?_
      by_cases h1 : ((fixed.source = 0#u128 || fixed.source = 1#u128) || decide (s120 = 255#u128)) = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        refine step_bindE (by unfold v6.multicast; exact step_bindE hd120 rfl) ?_
        by_cases h2 : (decide (d120 = 255#u128) || match cast with | .Unicast => false | _ => true) = true
        · cases cast <;> simp_all
        · cases cast <;> simp_all
    exact ⟨host, none, hrun, hostSameCore_refl host, ⟨rfl, rfl, rfl⟩, le_max_left _ _,
      by simpa using howes, rfl, rfl, by simpa using hlim, fun _ h => by cases h⟩
  · have hok_full : ConfigOk c e4 e6 g4 g6 := hok.toConfigOk (Or.inr he6)
    have hmtu1280 : 1280 ≤ c.mtu.val := (hostOf_mtu6_ge_1280 hok_full he6).1
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
    have hfix_some : ∃ fixed, ofix = some fixed := by
      cases ofix with
      | none =>
        exfalso; rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, _, hne6⟩
        · rw [List.length_map] at hlt; simp only [Slice.length] at h40; omega
        · exact hne6 hv6
      | some fx => exact ⟨fx, rfl⟩
    obtain ⟨fixed, rfl⟩ := hfix_some
    obtain ⟨sg, _, hnh6_spec⟩ :=
      next_hop6_at_static_spec (ipMem R MB) host s6 host.routes6.to_slice hs6 hs6le rfl fixed.source host.now
    let gw6' : U128 := sg.getD c.gateway6
    let c' : Config := { c with gateway6 := gw6' }
    let model : StackHost R MB := { host with config := c', routes6_len := 0#usize }
    have hok' : ConfigOk c' e4 e6 g4 g6 := {
      hop_limit_pos := hok_full.hop_limit_pos, reassembly_timeout_pos := hok_full.reassembly_timeout_pos
      any_ip_off := hok_full.any_ip_off, mtu_ge := hok_full.mtu_ge, mtu_le := hok_full.mtu_le
      addrs4_ok := hok_full.addrs4_ok, addrs6_ok := hok_full.addrs6_ok
      groups4_ok := hok_full.groups4_ok, groups6_ok := hok_full.groups6_ok }
    have hModEq : model = { host with config := { host.config with gateway6 := gw6' }, routes6_len := 0#usize } := by
      simp [model, c', hcfg]
    have hHopAll : ∀ (l : icmp.Limit),
        Host.next_hop6 (ipMem R MB) { host with limit := l } fixed.source =
        Host.next_hop6 (ipMem R MB)
          { host with config := { host.config with gateway6 := gw6' }, routes6_len := 0#usize, limit := l } fixed.source := by
      intro l
      obtain ⟨hop1, h1, h1eq⟩ := ok_of_spec hnh6_spec
      obtain ⟨hop2, h2, h2eq⟩ := ok_of_spec (next_hop6_spec (ipMem R MB) { model with limit := l } s6 hs6 hs6le rfl fixed.source)
      have h1' : Host.next_hop6 (ipMem R MB) { host with limit := l } fixed.source = ok hop1 := h1
      have h2' : Host.next_hop6 (ipMem R MB)
          { host with config := { host.config with gateway6 := gw6' }, routes6_len := 0#usize, limit := l } fixed.source = ok hop2 := by
        simpa [hModEq] using h2
      rw [h1', h2', h1eq, h2eq, hcfg]
    obtain ⟨h_m', owe, hrep_m, hcore_m, hlast_m, howes_m, hcnt_m, hsz_m, hlim_m, hpost_m⟩ :=
      v6_report_spec_3 (ipMem R MB) c' e4 e6 g4 g6 model q now cast hml rfl hok'
        ⟨s6, hs6, hs6le, hs6eq⟩ rfl howes hsz_ge hadd_cap hlim hmono inv0 inv1 inv2 h40 hv6 hdst_nl
        { error := .V6TimeExceeded 1#u8, group := false } (Or.inr (Or.inl ⟨1#u8, by decide, rfl⟩))
    let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
    let rep : v6.Report6 := { error := .V6TimeExceeded 1#u8, group := false }
    let m2 : StackHost R MB := { host with config := { host.config with gateway6 := gw6' }, routes6_len := 0#usize }
    have hrep_m2 : v6.report (ipMem R MB) m2 now cast invoking rep = ok h_m' := by
      dsimp only [m2]; rw [← hModEq]; exact hrep_m
    have hRestore :
        v6.report (ipMem R MB) host now cast invoking rep =
          ok { h_m' with config := host.config, routes6_len := host.routes6_len } ∧
        h_m'.routes4 = host.routes4 ∧ h_m'.routes6 = host.routes6 ∧ h_m'.last6_until = host.last6_until := by
      have hOwn : v6.Host.own6 (ipMem R MB) host fixed.destination = v6.Host.own6 (ipMem R MB) m2 fixed.destination := rfl
      have hTail : ∀ (from_ : U128),
          (do
            let o1 ← Host.next_hop6 (ipMem R MB) m2 fixed.source
            if core.option.Option.is_none o1 then ok m2
            else if m2.icmp.len >= m2.icmp.count then ok m2
            else do
              let (b4, l) ← icmp.Limit.take m2.limit now
              if b4 then do
                let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                let first ← v6.cut inv0 room
                let s1 ← Array.index_usize invoking 1#usize
                let i2 ← room - Slice.len first; let second ← v6.cut s1 i2
                let s2 ← Array.index_usize invoking 2#usize
                let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
                let third ← v6.cut s2 i6
                v6.send (ipMem R MB) { m2 with limit := l } (fixed.source, from_) rep.error
                  (Array.make 3#usize [first, second, third]) room
              else ok { m2 with limit := l }) = ok h_m' →
          (do
            let o1 ← Host.next_hop6 (ipMem R MB) host fixed.source
            if core.option.Option.is_none o1 then ok host
            else if host.icmp.len >= host.icmp.count then ok host
            else do
              let (b4, l) ← icmp.Limit.take host.limit now
              if b4 then do
                let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                let first ← v6.cut inv0 room
                let s1 ← Array.index_usize invoking 1#usize
                let i2 ← room - Slice.len first; let second ← v6.cut s1 i2
                let s2 ← Array.index_usize invoking 2#usize
                let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
                let third ← v6.cut s2 i6
                v6.send (ipMem R MB) { host with limit := l } (fixed.source, from_) rep.error
                  (Array.make 3#usize [first, second, third]) room
              else ok { host with limit := l }) =
            ok { h_m' with config := host.config, routes6_len := host.routes6_len } ∧
          h_m'.routes4 = host.routes4 ∧ h_m'.routes6 = host.routes6 ∧ h_m'.last6_until = host.last6_until := by
        intro from_ hT
        obtain ⟨o1, ho1, hT⟩ := Library.bind_ok_inv hT
        rw [hHopAll host.limit, ho1, bind_ok]
        by_cases hn : core.option.Option.is_none o1 = true
        · simp only [hn, ↓reduceIte, ok.injEq] at hT ⊢; subst hT; exact ⟨rfl, rfl, rfl, rfl⟩
        · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hT ⊢
          have himp_eq : m2.icmp = host.icmp := rfl
          rw [himp_eq] at hT
          by_cases hf : host.icmp.len >= host.icmp.count
          · simp only [hf, ↓reduceIte, ok.injEq] at hT ⊢; subst hT; exact ⟨rfl, rfl, rfl, rfl⟩
          · simp only [hf, ↓reduceIte] at hT ⊢
            obtain ⟨b4, l, hlim', hT⟩ := bind_pair_ok_inv hT
            refine and_step_bind_pair hlim' ?_
            cases b4 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hT ⊢; subst hT; exact ⟨rfl, rfl, rfl, rfl⟩
            | true =>
              simp only [↓reduceIte] at hT ⊢
              obtain ⟨i, hi, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hi ?_
              obtain ⟨room, hroom, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hroom ?_
              obtain ⟨first, hfirst, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hfirst ?_
              obtain ⟨s1, hs1, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hs1 ?_
              obtain ⟨i2, hi2, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hi2 ?_
              obtain ⟨second, hsec, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hsec ?_
              obtain ⟨s2, hs2, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hs2 ?_
              obtain ⟨i4, hi4, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hi4 ?_
              obtain ⟨i6, hi6, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hi6 ?_
              obtain ⟨third, hth, hT⟩ := Library.bind_ok_inv hT; refine and_step_bind hth ?_
              exact v6_send_restore_eq { host with limit := l } gw6' fixed.source from_ rep.error
                (Array.make 3#usize [first, second, third]) room (hHopAll l) h_m' hT
      unfold v6.report at hrep_m2 ⊢
      rw [show Array.index_usize invoking 0#usize = ok inv0 from rfl, bind_ok, hfix_ok, bind_ok] at hrep_m2 ⊢
      dsimp only at hrep_m2 ⊢
      obtain ⟨b0, hb0, hrep_m2⟩ := Library.bind_ok_inv hrep_m2; refine and_step_bind hb0 ?_
      by_cases hbad1 : ((fixed.source = 0#u128 || fixed.source = 1#u128) || b0) = true
      · simp only [hbad1, ↓reduceIte, ok.injEq] at hrep_m2 ⊢; subst hrep_m2; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hrep_m2 ⊢
        obtain ⟨b1, hb1, hrep_m2⟩ := Library.bind_ok_inv hrep_m2; refine and_step_bind hb1 ?_
        cases cast with
        | Broadcast | Multicast =>
          have hcond_t : ((b1 || decide (¬ False)) && decide (¬ (rep.group = true))) = true := by simp [rep]
          rw [ite_eq_left hcond_t] at hrep_m2 ⊢
          rw [Result.ok.injEq] at hrep_m2; subst hrep_m2; exact ⟨rfl, rfl, rfl, rfl⟩
        | Unicast =>
          have hcond_eq : ((b1 || decide (¬ True)) && decide (¬ (rep.group = true))) = b1 := by cases b1 <;> simp [rep]
          rw [hcond_eq] at hrep_m2 ⊢
          cases b1 with
          | true =>
            rw [ite_eq_left rfl] at hrep_m2 ⊢
            rw [Result.ok.injEq] at hrep_m2; subst hrep_m2; exact ⟨rfl, rfl, rfl, rfl⟩
          | false =>
            rw [ite_eq_right (by decide)] at hrep_m2 ⊢
            obtain ⟨b2, hb2, hrep_m2⟩ := Library.bind_ok_inv hrep_m2
            refine and_step_bind (hOwn.trans hb2) ?_
            cases b2 with
            | true => simp only [↓reduceIte] at hrep_m2 ⊢; exact hTail fixed.destination hrep_m2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hrep_m2 ⊢
              have hv6l_eq : m2.v6_len = host.v6_len := rfl
              rw [hv6l_eq] at hrep_m2
              by_cases hv6p : host.v6_len > 0#usize
              · simp only [hv6p, ↓reduceIte] at hrep_m2 ⊢
                obtain ⟨s1, hs1, hrep_m2⟩ := Library.bind_ok_inv hrep_m2; refine and_step_bind hs1 ?_
                obtain ⟨c0, hc0, hrep_m2⟩ := Library.bind_ok_inv hrep_m2; refine and_step_bind hc0 ?_
                exact hTail c0.address hrep_m2
              · simp only [hv6p, ↓reduceIte, ok.injEq] at hrep_m2 ⊢; subst hrep_m2; exact ⟨rfl, rfl, rfl, rfl⟩
    let h' : StackHost R MB := { h_m' with config := host.config, routes6_len := host.routes6_len }
    have hcore' : HostSameCore host h' := {
      config := rfl, v4 := hcore_m.v4, v4_len := hcore_m.v4_len, v6 := hcore_m.v6, v6_len := hcore_m.v6_len
      groups4 := hcore_m.groups4, groups4_len := hcore_m.groups4_len
      groups6 := hcore_m.groups6, groups6_len := hcore_m.groups6_len
      last4 := hcore_m.last4, last6 := hcore_m.last6
      redirect4_set := hcore_m.redirect4_set, redirect4_src := hcore_m.redirect4_src
      redirect4_dst := hcore_m.redirect4_dst, redirect4_tos := hcore_m.redirect4_tos
      redirect4_gw := hcore_m.redirect4_gw, ident4 := hcore_m.ident4, pmtu4 := hcore_m.pmtu4
      path_mtu_entries := hcore_m.path_mtu_entries, has_pmtu4 := hcore_m.has_pmtu4, has_pmtu6 := hcore_m.has_pmtu6
      routes4_len := hcore_m.routes4_len, routes6_len := rfl, payload_max := hcore_m.payload_max
      now := hcore_m.now, limit4 := hcore_m.limit4, want_wake := hcore_m.want_wake
      ident4_wake := hcore_m.ident4_wake, six := hcore_m.six, address_limits := hcore_m.address_limits
      pmtu6 := hcore_m.pmtu6, link_mtu6_acquiring4 := hcore_m.link_mtu6_acquiring4, icmp_count := hcore_m.icmp_count }
    refine ⟨h', owe, hRestore.1, hcore', ⟨hRestore.2.1, hRestore.2.2.1, hRestore.2.2.2⟩,
      hlast_m, howes_m, hcnt_m, hsz_m, hlim_m, fun f hf => ?_⟩
    subst hf
    obtain ⟨hs0, hs1, hsm, hallow, hrl, hflen, hftos, hftc, hfdst, _, hsrc_a, pk, x, hx_eq,
      henc, hmay, hexts, htail_pk, hi_enc⟩ := hpost_m
    exact ⟨hs0, hs1, hsm, hallow.resolve_right (by decide), hrl, hflen, hflen.trans hmtu1280,
      hftos, hftc, hfdst, hsrc_a, pk, x, hx_eq, henc, hmay, hexts, htail_pk, hi_enc⟩


end NativePrepareV6Report

#print axioms native_v6_report_time_exceeded_3

end StackGlue.Poll
