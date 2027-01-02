import IpLayer.Lemmas.Reassemble.SlotCalls
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.Id4.IdsOwe
import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.Reassemble.EndSlot
import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.V6.Reasm.V6TimedOut
import IpLayer.Top.Error4.EndQuiet
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.EndLost
import IpLayer.Top.Routed.PathRoom4
import IpLayer.Top.Runs.Counted4
import IpLayer.Top.Runs.EndOwes4

/-! # `Ip::end_slot` on an IPv4 reassembly

`end_slot4_routed`: with any static routes. `EndedSlot4.routed_inv` and `EndedSlot4.routed_step`: the state after it
and the event of the rules, for a host with routes. `end_slot4_spec` reads both off for a host without. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The host, read as `view`, owes the Time Exceeded `f` about the first fragment `z`. -/
structure Reported4 (c : Config) (cfg : HostConfig) (view : IpAdmissionView) (paths : HostPaths) (z : Zero)
    (f : StackBoundary.Frame) : Prop where
  /-- The host holds the destination or takes it in. -/
  ours : cfg.local4 (destination4 z.header) = true ∨
    (view.arrivesFor4 (wireSource4 z.invoking) (wireDestination4 z.invoking)).v4.isSome = true
  reply : TakenExpire4ReplyOk c cfg paths (view.arrivesFor4 (wireSource4 z.invoking) (wireDestination4 z.invoking))
    (selectRoute4 view.tried4 (wireSource4 z.invoking) view.stored) z [f]
  small : f.bytes.length ≤ 576
  apart : (view.arrivesFor4 (wireSource4 z.invoking) (wireDestination4 z.invoking)).OnlySelf4 f.bytes
  sent : ∃ from_ next most, view.nextHop4 view.stored from_ (wireSource4 z.invoking) 0#u8 = some next ∧
    20 + most ≤ c.mtu.val ∧ Part4 (wayBack4 from_ (wireSource4 z.invoking)) (natBytes 4 next.val) most f

/-- What `Ip::end_slot` leaves of the slot `atIdx`, whose IPv4 reassembly is `r`: the host `h1`, the table `r1` and
the Time Exceeded `owe`, if any. -/
structure EndedSlot4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (tableCfg : HostConfig)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize) (eff : U64)
    (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length) (r : FictionetSpec.Ip.Host.Reassembly)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owe : List StackBoundary.Frame) : Prop extends FreedSlot mem tableCfg s.reasm q.reasm atIdx ss hvl r1 where
  run : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 }
  /-- Only the messages owed change, and the counters they draw from. -/
  kept : h1 = { s.host with now := eff, icmp := h1.icmp, ident4 := h1.ident4 }
  owes : Owes mem h1.icmp (q.owed ++ owe)
  sameQueue : SameQueue mem [] s.host.icmp h1.icmp
  key : h1.ident4.key = s.host.ident4.key
  ids : IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h1)
  outcome :
    let cfg := hostOf c e4 e6 g4 g6
    let view := hostView c e4 e6 r4 r6 { s.host with now := eff }
    (owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨
      ∃ z, r.zero = some z ∧ Quiet4 cfg view z)) ∨
    ∃ z f, owe = [f] ∧ r.zero = some z ∧ r.abandoned = false ∧ Reported4 c cfg view q.paths z f

/-- `Ip::end_slot` on an active slot with an IPv4 key: the slot is freed, and the Time Exceeded about the
reassembly's first fragment is owed unless the host has a reason to stay quiet, or lost when the memory refuses its octets. -/
theorem end_slot4_routed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {tableCfg : HostConfig} (table : ReasmInv mem tableCfg s.reasm q.reasm)
    {atIdx : Usize} {eff : U64} (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val) {ss : Slice reasm.Slot} {bs : Slice U8}
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length) (active : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (four : (ss.val[atIdx.val]'hvl).key.version = .V4) {r : FictionetSpec.Ip.Host.Reassembly}
    (same : SlotMatches tableCfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r) :
    ∃ h1 r1, (∃ owe, EndedSlot4 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe) ∨
      ∃ no z, EndLost mem (hostOf c e4 e6 g4 g6) tableCfg r4 r6 s q atIdx eff ss hvl r h1 r1 no z := by
  obtain ⟨r1, freed, run⟩ := end_slot_frees table hat heff_ge heff_lt hss hvl active
  have quiet (ran : Ip.end_slot mem s atIdx eff = ok { s with host := { s.host with now := eff }, reasm := r1 })
      (why : r.zero = none ∨ r.abandoned = true ∨ ∃ z, r.zero = some z ∧
        Quiet4 (hostOf c e4 e6 g4 g6) (hostView c e4 e6 r4 r6 { s.host with now := eff }) z) :
      ∃ h1 r1, (∃ owe, EndedSlot4 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe) ∨
        ∃ no z, EndLost mem (hostOf c e4 e6 g4 g6) tableCfg r4 r6 s q atIdx eff ss hvl r h1 r1 no z :=
    ⟨_, r1, .inl ⟨[], { freed with
      run := ran, kept := rfl, owes := by simpa using hinv.owed, sameQueue := .rfl, key := rfl
      ids := .undrawn (IpLayerId4.hostIds_idle rfl heff_ge) (fun _ m => absurd m List.not_mem_nil)
      outcome := .inl ⟨rfl, why⟩ }⟩⟩
  by_cases first : (ss.val[atIdx.val]'hvl).phase = .Gathering ∧ 0 < (ss.val[atIdx.val]'hvl).head.val
  swap
  · exact quiet (run _ (ite_eq_right first)) ((same.no_first first).imp id .inl)
  have now_ := hinv.withNow heff_ge heff_lt
  obtain ⟨z, source, destination, datagram, zero, kept, octets, timed⟩ :=
    timed_out4_run table.wf hat hss hbs hvl first.1 first.2 four same
  obtain ⟨cast, class_, ours⟩ := now_.class4 kept
  replace timed := timed _ cast class_
  replace run (h1) (ran) := run h1 (by rw [ite_eq_left first, four]; exact timed.trans ran)
  by_cases report : z.linkGroup = false ∧ cast = .Ours ∧ source.val / 2 ^ 24 ≠ 0 ∧ source.val / 2 ^ 28 ≠ 15 ∧
      ¬ zeroNoErrorAbout4 z
  swap
  · refine quiet (run _ (ite_eq_right report)) (.inr (.inr ⟨z, zero, ?_⟩))
    cases group : z.linkGroup with
    | true => exact .suppressed (suppressed4_of_group group)
    | false =>
      by_cases about : zeroNoErrorAbout4 z
      · exact .noErrorAbout about
      · exact now_.quiet4 kept class_ fun ⟨ours, named, notClassE⟩ => report ⟨group, ours, named, notClassE, about⟩
  obtain ⟨alone, isOurs, named, notClassE, noError⟩ := report
  obtain ⟨valid, notOwn, own⟩ := ours isOurs
  have reads := now_.reads
  obtain ⟨sourceIs, destinationIs⟩ := kept.words
  have room : 28 ≤ c.mtu.val := by have := hinv.cfgOk.mtu_ge; split_ifs at this <;> omega
  obtain ⟨from_, picked, which⟩ := reads.source_for_error4_run destination source
  have apart (taken : ((hostView c e4 e6 r4 r6 { s.host with now := eff }).arrivesFor4 source destination).v4 =
      some source) : from_ = destination := by
    obtain ⟨rfl, takes, free, -⟩ := (IpAdmissionView.arrivesFor4_named _ _ _).2.2 _ taken
    exact reads.source_for_error4_own picked (IpAdmissionView.nextHop4_self takes free)
  have quoting := cut_to_fit_quotes (now_.path_room4 source) (by rw [hinv.cfgEq]; exact room) datagram
  rw [show ({ s.host with now := eff } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6).config = c from hinv.cfgEq,
      octets] at quoting
  obtain ⟨quote, cut, cutRun, cutSent, quoted, most, path, fits, within⟩ := quoting
  have lives : r.abandoned = false := by
    rcases same.phaseMatch with ⟨_, live⟩ | ⟨given, _⟩
    · exact live
    · rw [first.1] at given; cases given
  have short : 28 + cut.length ≤ 576 := by have := quoted.short; have := cutSent.length_le; omega
  obtain ⟨head, headRun, headIs⟩ := Library.usize_add_ok v4.HEADER 8#usize (by rw [IpEffect.v4_HEADER_eq]; scalar_tac)
  replace headIs : head.val = 28 := by rw [headIs, IpEffect.v4_HEADER_eq]; rfl
  obtain ⟨len, lenRun, lenIs⟩ := Library.usize_add_ok head (Slice.len cut) (by show _ + cut.length ≤ _; scalar_tac)
  replace lenIs : len.val = 28 + cut.length := by rw [lenIs, headIs]; rfl
  obtain ⟨given, ring, no, asks, asked⟩ := now_.asks_timeout (len := len)
    (by rw [← hinv.placesFrozen, hinv.messages]; exact hinv.place (Nat.zero_lt_of_lt freed.fewer))
    (by have := hinv.mtu_le_longest; rw [hinv.icmpRoom.longest (hinv.ringFrozen ▸ hinv.ringPos)] at this; dsimp only; omega)
  have toldRun : told4 mem { s.host with now := eff } from_ source cut =
      if given then v4.send mem { s.host with now := eff, icmp := ring } (from_, source) (.V4TimeExceeded 1#u8) cut
      else ok { s.host with now := eff, icmp := ring } := by
    unfold told4
    rw [headRun, bind_ok, lenRun, bind_ok, asks, Library.bind_ok_pair]
  replace run (h1) (told : told4 mem { s.host with now := eff } from_ source cut = ok h1) := run h1 (by
    rw [ite_eq_left ⟨alone, isOurs, named, notClassE, noError⟩, picked, bind_ok, cutRun, bind_ok, told])
  cases asked with
  | @refused _ no sameRing owes_ lost =>
    refine ⟨_, r1, .inr ⟨no, z, { freed with
      run := run _ toldRun
      first := zero, live := lives
      lost := ⟨len.val, ?_, _, {
        prefix_ := .unneeded, whole := fun _ => ⟨rfl, rfl⟩, same := rfl, asked := .refused sameRing owes_ lost, free := nofun }⟩
      due := by
        unfold EndDue keyOf
        rw [four]
        exact ⟨noError, notOwn⟩ }⟩⟩
    have quotes : quote.length ≤ z.invoking.length := by have := quoted.quote.1.length_le; rwa [wire_length] at this
    have := cutSent.length_le
    omega
  | @room _ sameRing hasRoom => ?_
  obtain ⟨h1, owe, went, sent⟩ := v4_send_hop hinv.memLaws (host := { s.host with now := eff, icmp := ring }) hinv.cfgEq room
    from_ source (.V4TimeExceeded 1#u8) (lenIs ▸ hasRoom) cutSent
    (.timeExceeded 1 (wire quote.val)) ⟨rfl, rfl⟩ (quote_header quoted.quote kept.trusted) (by have := hinv.cfgOk.mtu_le; omega)
    path (by omega) within (reads.next_hop4_for_run from_ source 0#u8)
  have ran := run h1 (toldRun.trans went)
  have ids := (sent.ids hasRoom.owes hinv.ident4Key heff_lt).after (IpLayerId4.hostIds_idle (host := s.host) rfl heff_ge)
  rcases sent.one fits with ⟨rfl, silent⟩ | ⟨next, f, out, rfl, found, frame⟩
  · refine ⟨h1, r1, .inl ⟨[], { freed with
      run := ran, kept := sent.kept, owes := sent.owes, sameQueue := sameRing.trans sent.sameQueue
      key := sent.key, ids
      outcome := .inl ⟨rfl, .inr (.inr ⟨z, zero, .noHop ?_⟩)⟩ }⟩⟩
    rw [sourceIs, destinationIs]
    exact reads.source_for_error4_silent picked silent
  · obtain ⟨_, goes, part⟩ := sent.part f (List.mem_singleton_self f)
    refine ⟨h1, r1, .inl ⟨[f], { freed with
      run := ran, kept := sent.kept, owes := sent.owes, sameQueue := sameRing.trans sent.sameQueue
      key := sent.key, ids
      outcome := .inr ⟨z, f, rfl, zero, lives, {
        ours := ?_
        reply := by
          rw [sourceIs, destinationIs, now_.tried4]
          exact now_.reply4 fresh kept quoted alone named notClassE noError valid own which apart found frame
            (by have := frame.length_eq; omega)
        apart := by
          rw [sourceIs, destinationIs]
          intro to_
          unfold TakenAddress.names4 at to_ ⊢
          cases named : ((hostView c e4 e6 r4 r6 { s.host with now := eff }).arrivesFor4 source destination).v4 with
          | none => rw [named] at to_; cases to_
          | some a =>
            rw [named, show destination4 f.bytes = natBytes 4 source.val from congrArg PathKey.destination part.goes] at to_
            obtain rfl : source = a := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _)
              (beq_iff_eq.mp to_))
            rw [show source4 f.bytes = natBytes 4 from_.val from congrArg PathKey.source part.goes, apart named,
              ((IpAdmissionView.arrivesFor4_named _ _ _).2.2 _ named).1]
            exact beq_self_eq_true _
        small := by have := frame.length_eq; omega
        sent := ⟨from_, _, _, by rw [sourceIs]; exact goes, sent.within, by rw [sourceIs]; exact part⟩ }⟩ }⟩⟩
    rw [kept.kept, sourceIs, destinationIs, kept.destination_octets, local4_hostOf_iff]
    exact own.imp (fun held => by
      obtain ⟨cidr, inside, equal⟩ := List.any_eq_true.mp held
      exact ⟨cidr, inside, by rw [of_decide_eq_true equal]⟩) (fun taken => by rw [taken]; rfl)

/-- What `Ip.end_slot` does to the IPv4 reassembly in slot `atIdx` past its deadline: the host
`h1` and reassembly `r1` after it, refining `expireReasm4` owing the frames `owe`. -/
structure EndSlot4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (atIdx : Usize) (eff : U64) (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owe : List StackBoundary.Frame) : Prop where
  run : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 }
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.expireReasm4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
        { q with owed := q.owed ++ owe,
                 reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) }
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h1, reasm := r1 }
        { q with owed := q.owed ++ owe,
                 reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  now_eq : h1.now.val = eff.val
  limit_last : h1.limit.last = s.host.limit.last
  want_wake : h1.want_wake = s.host.want_wake
  six : h1.six = s.host.six := by rfl
  sameQueue : SameQueue mem [] s.host.icmp h1.icmp
  owe_len : owe.length ≤ 1
  ids : IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h1)
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 1280
  /-- The slot is freed and every other slot is kept. -/
  slots_free : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }

section Ended

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c c₀ : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {tableCfg : HostConfig}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {atIdx : Usize} {eff : U64}
    {ss : Slice reasm.Slot} {hvl : atIdx.val < ss.val.length} {r : FictionetSpec.Ip.Host.Reassembly}
    {h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {owe : List StackBoundary.Frame}

theorem EndedSlot4.ends_le (ended : EndedSlot4 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe) :
    (owe.filter endsMessage).length ≤ 1 :=
  (List.length_filter_le _ _).trans (by rcases ended.outcome with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp)

theorem EndedSlot4.frame (ended : EndedSlot4 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe)
    {f : StackBoundary.Frame} (member : f ∈ owe) :
    f.bytes.length ≤ 576 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ OwedHeader f.bytes := by
  rcases ended.outcome with ⟨rfl, _⟩ | ⟨z, f', rfl, _, _, report⟩
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    obtain ⟨_, _, _, _, within, part⟩ := report.sent
    exact ⟨report.small, part.length.trans within, part.tos, part.header⟩

/-- With static routes the state after the end is again one between two calls. -/
theorem EndedSlot4.routed_inv (ended : EndedSlot4 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe)
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (heff_ge : s.host.now.val ≤ eff.val)
    (heff_lt : eff.val < U64.max) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
      { q with owed := q.owed ++ owe
               reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } := by
  have freed := (hinv.withNow heff_ge heff_lt).ending ended.table List.filter_sublist ended.count ended.data_max
    ended.holding
  have at_ := freed.owing4 ended.owes ended.sameQueue ended.key
    (fun f member => (ended.frame member).2) ((taken_owing ended.ends_le (.inr (.inr ended.fewer))).trans hinv.waits)
  rwa [← ended.kept] at at_

/-- With static routes the end is one event of the rules, with its reason. -/
theorem EndedSlot4.routed_step (ended : EndedSlot4 mem c e4 e6 r4 r6 g4 g6 tableCfg s q atIdx eff ss hvl r h1 r1 owe)
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (heff_ge : s.host.now.val ≤ eff.val)
    (heff_lt : eff.val < U64.max) (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (four : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (entry : (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ q.reasm) (unfinished : ¬ ∃ n z, Finished r n z)
    (due : r.deadline ≤ eff.val) {st : IpEvolvedState} (state : st.q = q) (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (anyIp : st.anyIp = c.any_ip) (addresses : st.addrs4 = e4) (rows4 : st.tried4 = r4)
    (idKey : c.ipv4_id_key = c₀.ipv4_id_key) :
    ∃ ev, ReasonedStep c₀ st ev
        { st with q := { q with owed := q.owed ++ owe
                                reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } } ∧
      ev.reasmEnd = some (eff.val, keyOf (ss.val[atIdx.val]'hvl).key) ∧
      ∀ st', RoutedIds c₀ st (IpLayerId4.hostIds s.host) ev st' (IpLayerId4.hostIds h1) := by
  subst state
  have ids := ended.ids.of_key idKey
  have now_ := hinv.withNow heff_ge heff_lt
  set view := hostView c e4 e6 r4 r6 { s.host with now := eff } with viewIs
  have key : ∃ a b p i, keyOf (ss.val[atIdx.val]'hvl).key = .v4 a b p i := by
    unfold keyOf; rw [four]; exact ⟨_, _, _, _, rfl⟩
  have takes (p : List UInt8) : st.takenFor4 eff p = view.arrivesFor4 (wireSource4 p) (wireDestination4 p) :=
    IpEvolvedState.takenFor4_view (view := view) anyIp.symm addresses.symm ((now_.tried4 _).trans rows4.symm) hinv.loopback.symm p
  have mtu : c₀.mtu.val = c.mtu.val := congrArg HostConfig.mtu4 host
  have ordered (why : (owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨
        ∃ z, r.zero = some z ∧ st.QuietEnd4 c₀ eff.val z)) ∨
      ∃ z, r.zero = some z ∧ r.abandoned = false ∧
        (st.hostConfig c₀).local4 (destination4 z.header) = true ∧
        OrderedExpire4ReplyOk c₀ (st.hostConfig c₀) st.tried4 st.routes6 st.q.paths eff.val z owe) :
      ReasonedStep c₀ st (.orderedExpire4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
        { st with q := { st.q with owed := st.q.owed ++ owe
                                   reasm := st.q.reasm.filter
                                     (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } } :=
    ⟨⟨r, entry, key, due, unfinished, why, by simp [hinv.heldNone]⟩, trivial, fun _ _ rule => by cases rule⟩
  rcases ended.outcome with ⟨none_, why⟩ | ⟨z, f, one, zero, live, report⟩
  · exact ⟨_, ordered (.inl ⟨none_, why.imp id (.imp id fun ⟨z, zero, quiet⟩ =>
      ⟨z, zero, quiet.quietEnd4 now_ fresh host rows4 rfl (takes _)⟩)⟩), rfl, fun _ => ids⟩
  have reply : TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths (st.takenFor4 eff z.invoking)
      (selectRoute4 st.tried4 (wireSource4 z.invoking) eff) z owe := by
    have given := report.reply
    rw [now_.tried4] at given
    rw [host, takes, rows4, one]
    unfold TakenExpire4ReplyOk at given ⊢
    rw [mtu]; exact given
  cases taken : (st.takenFor4 eff z.invoking).v4 with
  | some _ =>
    have step := expire4_owes_step entry key due unfinished zero live (by rw [taken]; rfl) reply
    simp only [hinv.heldNone, reduceCtorEq, ↓reduceIte] at step
    have apart : ∀ g ∈ owe, (st.takenFor4 eff z.invoking).OnlySelf4 g.bytes := by
      rw [one, takes]; exact List.forall_mem_singleton.mpr report.apart
    refine ⟨_, ⟨by simpa only [hinv.heldNone] using step, by exact apart, fun _ _ rule more owed f inside => ?_⟩, by exact rfl,
        fun _ => ids⟩
    cases rule
    obtain rfl := List.append_cancel_left owed
    obtain ⟨_, _, _, _, _, part⟩ := report.sent
    obtain ⟨_, _, _, _, _, _, _, _, each⟩ := (ordered_reply4_iff (r6 := st.tried6) hinv.paths.failed _ _ _ _).mpr reply
    refine ⟨eff.val, .inr rfl, ?_⟩
    rw [ite_eq_right (by obtain rfl := List.mem_singleton.mp (one ▸ inside); rw [part.first]; decide)]
    exact (each f inside).2.2
  | none =>
    have empty : st.takenFor4 eff z.invoking = {} := by
      rw [takes] at taken ⊢; exact (view.arrivesFor4_named _ _).2.1 taken
    refine ⟨_, ordered (.inr ⟨z, zero, live, ?_, ?_⟩), rfl, fun _ => ids⟩
    · rw [host]
      exact report.ours.resolve_right (by rw [← takes, taken]; simp)
    · rw [empty] at reply
      simpa only [hostConfigTaking_none] using (ordered_reply4_iff hinv.paths.failed _ _ _ _).mpr reply

end Ended

/-- Without static routes the invariant holds again after the end. -/
theorem EndedSlot4.inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {atIdx : Usize} {eff : U64} {ss : Slice reasm.Slot}
    {hvl : atIdx.val < ss.val.length} {r : FictionetSpec.Ip.Host.Reassembly}
    {h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {owe : List StackBoundary.Frame}
    (ended : EndedSlot4 mem c e4 e6 [] [] g4 g6 (hostOf c e4 e6 g4 g6) s q atIdx eff ss hvl r h1 r1 owe)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    IpInv mem c e4 e6 g4 g6 { s with host := h1, reasm := r1 }
      { q with owed := q.owed ++ owe
               reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } := by
  have now_ := ipInv_with_now hinv eff heff_ge heff_lt
  rw [ended.kept]
  refine IpInvFrame.inv_frame now_ [.icmp, .ident4, .reasmMemory, .reasmSlots,
    .reasmEarliest] [.owed, .reasm]
      (by ip_frame_same [ended.sameQueue.count_eq, ended.sameQueue.most_eq, ended.count, ended.data_max, ended.holding])
    (by ip_frame_same) (by
      ip_frame_rest
      case owed => exact ended.owes
      case icmpRoom => exact ended.data_max ▸ hinv.icmpRoom.same ended.sameQueue
      case ident4Key => exact ended.key.trans hinv.ident4Key
      case owedOk =>
        refine hinv.owedOk.append hinv.paths fun f new => ?_
        rcases ended.outcome with ⟨rfl, _⟩ | ⟨z, f', rfl, _, _, report⟩
        · cases new
        · obtain rfl := List.mem_singleton.mp new
          obtain ⟨_, _, _, found, within, part⟩ := report.sent
          rw [hostView_nextHop4_noRoutes now_.redirect_routed] at found
          exact part.owed_ok within found e6 g4 g6
      case waits => exact (taken_owing ended.ends_le (.inr (.inr ended.fewer))).trans hinv.waits
      case reasm => exact ended.table
      case reasmV4Ok => exact fun k r member four => hinv.reasmV4Ok k r (List.mem_filter.mp member).1 four
      case sound => exact fun k r member => hinv.sound k r (List.mem_filter.mp member).1
      case v4Live => exact fun s d p i r member => hinv.v4Live s d p i r (List.mem_filter.mp member).1)

/-- `Ip::end_slot` on an active slot with an IPv4 key whose reassembly `r_ent` is unfinished and past its
deadline `eff`: one `expireReasm4` step or one loss, the slot freed, `IpInv` kept. -/
theorem end_slot4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.deadline ≤ eff.val) :
    ∃ h1 r1, (∃ owe, EndSlot4Post mem c e4 e6 g4 g6 s q atIdx eff ss hvl h1 r1 owe) ∨
      ∃ no z, EndLost mem (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6) [] [] s q atIdx eff ss hvl r_ent h1 r1 no z := by
  have routed := RoutedInv.of_ipInv hinv
  obtain ⟨h1, r1, ended⟩ := end_slot4_routed routed (.inl rfl) hinv.reasm heff_ge heff_lt hat hss hbs hvl hsl_act
    hv4 hmatch
  refine ⟨h1, r1, ended.imp_left fun ⟨owe, ended⟩ => ?_⟩
  have key : ∃ a b p i, keyOf (ss.val[atIdx.val]'hvl).key = .v4 a b p i := by
    unfold keyOf; rw [hv4]; exact ⟨_, _, _, _, rfl⟩
  have keeps {α : Type} (part : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → α)
      (same : part { s.host with now := eff, icmp := h1.icmp, ident4 := h1.ident4 } = part s.host) : part h1 = part s.host := by
    rw [ended.kept]; exact same
  refine ⟨owe, { ended with
    slots_free := ended.slots_freed
    inv := ended.inv hinv heff_ge heff_lt
    now_eq := by rw [ended.kept]
    limit_last := keeps (·.limit.last) rfl
    want_wake := keeps (·.want_wake) rfl
    six := keeps (·.six) rfl
    owe_len := by rcases ended.outcome with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp
    owe_size := fun f member => Nat.le_trans (ended.frame member).1 (by decide)
    step := StepExpireReasm4Facts.step (r := r_ent)
      { mem := hmem, key_v4 := key, timed_out := hexp_rfc, unfinished := hunf
        reply := ?_
        state_eq := by simp [hinv.heldNone] } }⟩
  rcases ended.outcome with ⟨none_, why⟩ | ⟨z, f, one, zero, live, report⟩
  · refine .inl ⟨none_, ?_⟩
    rcases why with no | gone | ⟨z, zero, quiet⟩
    · exact .inl no
    · exact .inr (.inl gone)
    rcases hmatch.phaseMatch with ⟨gathering, _⟩ | ⟨_, gone⟩
    swap; · exact .inr (.inl gone)
    have held := ((hmatch.gathering gathering).zero_kept z zero).2.2.2
    rw [hv4] at held
    obtain ⟨_, long, _, _, taken, _, _, _, _, _, _, _, _, destined, _⟩ := held
    refine .inr (.inr ⟨z, zero, quiet.quoteSilent (s := { s with host := { s.host with now := eff } }) hinv.paths
      hinv.redir_usable hinv.redirect_routed ?_⟩)
    rw [← taken, show destination4 (z.invoking.take (ss.val[atIdx.val]'hvl).head.val) = destination4 z.invoking by
      unfold destination4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]]
    exact destined
  · obtain ⟨some_, owed, full, out, x, response, cut, carries, _⟩ := report.reply
    rw [hostView_arrives_noRoutes, hostConfigTaking_none] at response cut carries
    exact .inr ⟨by rw [one]; exact some_, z, full, out, x, zero, live, owed, cut, by rw [one]; exact carries, response⟩

end IpLayerV4

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem ip_end_slot_moves (laws : MemLaws mem) {i : Usize}
    (ran : Ip.end_slot mem ip i now = ok ip') : IpMoves mem now ip ip' := by
  unfold Ip.end_slot at ran
  obtain ⟨read, time, ran⟩ := Library.bind_ok_inv ran
  have le := call_time_le time
  obtain ⟨moved, pick, ran⟩ := Library.bind_ok_inv ran
  have value := IpLayerHost.later_clock_val pick
  obtain ⟨slot, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨h1, host, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  refine .of_kept (.trans (.to_clock (t := moved) (by omega) (by omega)) ?_) (reasm_free_slots laws free).1
  split at host
  · split at host
    · exact .of_owed (v4_timed_out_owed ..) host
    · exact .of_owed (v6_timed_out_owed ..) host
  · cases Library.ok_inj host; exact .refl _

end IpLayerMoves
