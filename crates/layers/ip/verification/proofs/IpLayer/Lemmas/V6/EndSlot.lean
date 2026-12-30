import IpLayer.Lemmas.Reassemble.EndSlot
import IpLayer.Lemmas.V6.Reasm.V6TimedOut
import IpLayer.Lemmas.SpecFields.ReasmSlots
import IpLayer.Lemmas.SpecFields.ReasmFind
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.FirstHop6
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.TakenState

/-! # `Ip::end_slot` on an IPv6 reassembly

`end_slot6_routed`: with any static routes. `EndedSlot6.routed_inv` and `EndedSlot6.inv`: what holds of the state
after it, with routes and without; `end_slot6_spec` puts the last two together. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerTop IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `Ip::end_slot` on an expired IPv6 slot `atIdx` gives: the host `h1`, the
reassembly `r1` and the Time Exceeded frame owed, if any. -/
structure EndSlot6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize) (eff : U64)
    (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owe : Option StackBoundary.Frame) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  end_slot_ok : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 }
  prefix_run : Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig eff.val)) left
  retained : left = { q with owed := left.owed }
  went : WholeDrops (outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths ·) q.owed drops left.owed
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices left
        (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
        { left.owe left.paths owe with
          reasm := left.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
          errors6 := left.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h1, reasm := r1 }
        { left.owe left.paths owe with
          reasm := left.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
          errors6 := left.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  core : HostSameCore { s.host with now := eff } h1
  owe_size : (∀ f, owe = some f → f.bytes.length ≤ 1280)
  /-- The slot is freed and every other slot kept. -/
  slots_freed : (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free })

/-- What `Ip::end_slot` leaves of the slot `atIdx` whose reassembly `r` is past its deadline: the host `h1`, the
table `r1` and the Time Exceeded `owe`, if any. -/
structure EndedSlot6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (tableCfg : HostConfig)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize) (eff : U64)
    (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length) (r : FictionetSpec.Ip.Host.Reassembly)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owe : Option StackBoundary.Frame) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop
    extends FreedSlot mem tableCfg s.reasm q.reasm atIdx ss hvl r1 where
  prefix_ : ∃ ring, ReportPrefix mem (hostOf c e4 e6 g4 g6)
    { s.host with now := eff } q eff eff.val ring left drops
  run : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 }
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices left
    (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
    { left.owe left.paths owe with
      reasm := left.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
      errors6 := left.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  core : HostSameCore { s.host with now := eff } h1
  /-- Only what the host owes changes. -/
  kept : h1 = withOwed { s.host with now := eff } (hostOwed h1)
  last : h1.limit.last.val ≤ eff.val
  owes : Owes mem h1.icmp (left.owed ++ owe.toList)
  size : h1.icmp.size = s.host.icmp.size
  limit : LimitInv h1.limit (left.errors6 ++ (owe.map (fun _ => eff.val)).toList)
  sent : ∀ f, owe = some f → f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧
    ∃ dst, Goes6 (hop6Of (router6 c r6 dst eff) e6 dst) dst f
  quiet : owe = none → QuietEnd6 (hostOf c e4 e6 g4 g6) r4 r6 left eff.val r

/-- `Ip::end_slot` on an active slot with an IPv6 key whose reassembly `r_ent` is unfinished and past its
deadline `eff`: one `expireReasm6` step, and the slot is free. -/
theorem end_slot6_routed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false)
    {tableCfg : HostConfig} (table : ReasmInv mem tableCfg s.reasm q.reasm)
    (hinv6 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hmatch : SlotMatches tableCfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.deadline ≤ eff.val) :
    ∃ h1 r1 owe left drops, EndedSlot6 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r_ent h1 r1 owe left drops := by
  obtain ⟨r1, freed, run⟩ := end_slot_frees table hat heff_ge heff_lt hss hvl hsl_act
  have hk6 : ∃ sv dv iv, keyOf (ss.val[atIdx.val]'hvl).key = .v6 sv dv iv := by
    unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
  by_cases first : (ss.val[atIdx.val]'hvl).phase = .Gathering ∧ 0 < (ss.val[atIdx.val]'hvl).head.val
  · obtain ⟨h1, owe, left, drops, hto⟩ :=
      v6_timed_out_routed mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q
        (hinv.withNow heff_ge heff_lt) entries table atIdx eff rfl hat ss bs hss hbs hvl first.1 first.2 hv6 _ r_ent hmem
        hmatch hexp_rfc hunf (hinv6 _ r_ent hmem hk6).1
    exact ⟨h1, r1, owe, left, drops, { freed, hto with
      run := run h1 (by rw [ite_eq_left first, hv6]; exact hto.run)
      kept := kept_of_owed (IpLayerMoves.v6_timed_out_owed (now := eff) mem { s.host with now := eff } s.reasm atIdx
        (by rw [callNow_val]; exact Nat.min_le_left _ _)) hto.run }⟩
  · exact ⟨{ s.host with now := eff }, r1, none, q, [], { freed with
      prefix_ := ⟨s.host.icmp, .unneeded⟩
      run := run _ (ite_eq_right first)
      step := StepExpireReasm6Facts.step (r := r_ent)
        { mem := hmem, key_v6 := hk6, timed_out := hexp_rfc, unfinished := hunf, reply := trivial
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn] }
      core := hostSameCore_refl _
      kept := rfl
      last := Nat.le_trans hinv.limitLeNow heff_ge
      owes := by simpa using hinv.owed
      size := rfl
      limit := by simpa using hinv.limit
      sent := fun _ no => by cases no
      quiet := fun _ => (hmatch.no_first first).imp id .inl }⟩

section Ended

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {atIdx : Usize} {eff : U64}
    {ss : Slice reasm.Slot} {hvl : atIdx.val < ss.val.length} {r : FictionetSpec.Ip.Host.Reassembly}
    {h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {owe : Option StackBoundary.Frame} {left : Whole.State} {drops : List StackBoundary.Frame}

/-- With static routes the state after the end is again one between two calls. -/
theorem EndedSlot6.routed_inv {tableCfg : HostConfig}
    (ended : EndedSlot6 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe left drops)
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (heff_ge : s.host.now.val ≤ eff.val)
    (heff_lt : eff.val < U64.max) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
      { left.owe left.paths owe with
        reasm := left.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
        errors6 := left.errors6 ++ (owe.map (fun _ => eff.val)).toList } := by
  obtain ⟨ring, prefix_⟩ := ended.prefix_
  have same := congrArg Whole.State.reasm prefix_.state
  have settled := prefix_.routed_inv (hinv.withNow heff_ge heff_lt)
  have at_ := settled.owing (o := hostOwed h1) ended.last ended.owes
    (ended.core.icmp_count.trans prefix_.count.symm) (ended.size.trans prefix_.size.symm)
    (congrArg _ ended.core.ident4) ended.limit
    (by show h1.limit4.tokens.val ≤ 10; rw [ended.core.limit4]; exact hinv.limit4)
    (by rw [show (hostOwed h1).2.2.2.2 = s.host.ident6 from ended.core.ident6]; exact settled.counts6)
    (fun f same => by
      obtain ⟨_, fits, _, goes⟩ := ended.sent f (by simpa using same)
      exact ⟨fits, goes.tos, goes.header⟩)
  rw [← ended.kept] at at_
  exact at_.ending (by simpa only [same] using ended.table) (fun _ member => (List.mem_filter.mp member).1)
    ended.count ended.data_max ended.holding

/-- With static routes the end is one event of the rules, with its reason. -/
theorem EndedSlot6.routed_step {tableCfg : HostConfig} {st : IpEvolvedState} {c₀ : Config}
    (ended : EndedSlot6 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe left drops)
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false)
    (entry : (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ q.reasm)
    (state : st.q = left) (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (rows4 : st.tried4 = r4) (rows6 : st.tried6 = r6) :
    ReasonedStep c₀ st (.evolved (.normal (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)))
      { st with q := { st.q.owe st.q.paths owe with
        reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
        errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList } } := by
  obtain ⟨_, prefix_⟩ := ended.prefix_
  have kept := prefix_.state
  have entry' : (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ left.reasm := by rw [kept]; exact entry
  have paths : left.paths = q.paths := by rw [kept]
  cases state
  refine ⟨⟨.normal id _ (by simp [Whole.Ev.Reconfig]) (by have step := ended.step; rwa [← host] at step), IpEvolvedEv.noEnd4 rfl⟩, ?_,
    fun _ _ rule more owed f inside => ?_⟩
  · cases owe with
    | none => exact ⟨r, entry', by rw [host, rows4, rows6]; exact ended.quiet rfl⟩
    | some _ => trivial
  · cases rule
    obtain rfl := List.append_cancel_left owed
    obtain ⟨_, _, dst, goes⟩ := ended.sent f (by simpa using inside)
    refine ⟨eff.val, .inr rfl, ?_⟩
    rw [hostConfigTaking_none, host, rows4, rows6, paths]
    exact goes.first_hop hinv.paths entries (selectRoute6_longest _ dst eff) e4 r4 g4 g6

/-- Without static routes too. -/
theorem EndedSlot6.inv
    (ended : EndedSlot6 mem c e4 e6 [] [] g4 g6 (hostOf c e4 e6 g4 g6) s q atIdx eff ss hvl r h1 r1 owe left drops)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    IpInv mem c e4 e6 g4 g6 { s with host := h1, reasm := r1 }
      { left.owe left.paths owe with
        reasm := left.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
        errors6 := left.errors6 ++ (owe.map (fun _ => eff.val)).toList } := by
  obtain ⟨ring, prefix_⟩ := ended.prefix_
  have settled := prefix_.ip_inv (ipInv_with_now hinv eff heff_ge heff_lt)
  have core : HostSameCore { s.host with now := eff, icmp := ring } h1 :=
    { ended.core with icmp_count := ended.core.icmp_count.trans prefix_.count.symm }
  have at_ := ipInv_of_hostSameCore
    (q' := { left.owe left.paths owe with errors6 := left.errors6 ++ (owe.map (fun _ => eff.val)).toList })
    settled h1 core rfl rfl rfl ended.owes (ended.size.trans prefix_.size.symm)
    (by
      rw [hostSameCore_redirOf ended.core]
      refine settled.owedOk.append settled.paths fun f new => ?_
      obtain ⟨_, fits, dst, goes⟩ := ended.sent f (by simpa using new)
      exact goes.owed_ok e4 g4 g6 _ fits) ended.limit (by rw [ended.core.now_eq]; exact ended.last)
  refine IpInvFrame.inv_frame at_ [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
    (by ip_frame_same [ended.count, ended.data_max, ended.holding]) (by ip_frame_same) (by
      ip_frame_rest
      case reasm =>
        have same := congrArg Whole.State.reasm prefix_.state
        simpa only [same] using ended.table
      case reasmV4Ok => exact fun k0 r0 member four => settled.reasmV4Ok k0 r0 (List.mem_filter.mp member).1 four
      case sound => exact fun k0 r0 member => settled.sound k0 r0 (List.mem_filter.mp member).1
      case v4Live =>
        exact fun s0 d0 p0 i0 r0 member => settled.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp member).1)

end Ended

theorem end_slot6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.deadline ≤ eff.val) :
    ∃ h1 r1 owe left drops, EndSlot6Post mem c e4 e6 g4 g6 s q atIdx eff ss hvl h1 r1 owe left drops := by
  obtain ⟨h1, r1, owe, left, drops, ended⟩ := end_slot6_routed mem c e4 e6 [] [] g4 g6 s q (.of_ipInv hinv)
    (fun no => absurd rfl no) hinv.reasm (reasmV6Inv_stored hinv6) atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl
    hsl_act hv6 r_ent hmem hmatch hunf hexp_rfc
  obtain ⟨_, prefix_⟩ := ended.prefix_
  exact ⟨h1, r1, owe, left, drops,
    { end_slot_ok := ended.run
      prefix_run := prefix_.runs
      retained := prefix_.state
      went := prefix_.went
      step := ended.step
      inv := ended.inv hinv heff_ge heff_lt
      count := ended.count
      data_max := ended.data_max
      holding := ended.holding
      core := ended.core
      owe_size := fun f same => (ended.sent f same).1
      slots_freed := ended.slots_freed }⟩

end IpLayerV6
