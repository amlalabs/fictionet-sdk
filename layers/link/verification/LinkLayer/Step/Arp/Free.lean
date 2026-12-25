import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Station

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `free_spec`, `address4_spec`, `request_header_upward_length_le`, `request_header_some_post`, `write_request_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

theorem free_spec (s : ArrayLink) (at' : Usize) (now : U64) (hlt : at'.val < 8) :
    ∃ b, fictionet_layer_link.Link.free Mem s at' now = ok b ∧
      ∀ n, s.neighbours.val[at'.val]? = some n →
        (b = true ↔ ArpSlotReusable n now) := by
  have bound : at'.val < s.neighbours.val.length := by rwa [nb_len_8]
  let row := s.neighbours.val[at'.val]'bound
  have entry : s.neighbours.val[at'.val]? = some row := List.getElem?_eq_getElem bound
  obtain ⟨b, read, reflects⟩ := free_arp_neighbour_read s at' now row entry
  refine ⟨b, read, fun n sameSlot => ?_⟩
  rw [entry, Option.some.injEq] at sameSlot
  rw [← sameSlot]
  exact reflects

/-- What `address4_spec` gives about `s'`, `q'`. -/
structure Address4SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Address4Request) (s' : ArrayLink) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.address4 Mem s rq = ok s'
  step : _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q'
  inv : StateInv c s' q'

theorem address4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', Address4SpecPost c s q rq s' q' := by
  obtain ⟨s', q', address4_spec_with_frame_post⟩ := address4_spec_with_frame inv rq
  have run := address4_spec_with_frame_post.run
  have step := address4_spec_with_frame_post.step
  have valid := address4_spec_with_frame_post.inv
  exact ⟨s', q', { run := run, step := step, inv := valid }⟩

/-- Preparing an ARP request can append failure notices and retains unread notices. -/
theorem request_header_upward_length_le {c : _root_.Link.Calls.Config}
    {s final : ArrayLink} {q : _root_.Link.Calls.State} {output}
    (inv : StateInv c s q)
    (run : fictionet_layer_link.Link.request_header Mem s = ok (output, final)) :
    s.owed_up_len.val ≤ final.owed_up_len.val := by
  cases (request_header_effect Mem s output final).mp run with
  | early before => exact le_refl _
  | @scanned s1 s2 o due fail scan =>
    obtain ⟨scanned, _, scanRun, trace⟩ :=
      fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    rw [scanRun] at fail
    have sameScan := Result.ok_injective fail
    subst s1
    rw [scan.frame]
    exact (arp_failure_scan_finished trace).1

/-- Rechecking an offered ARP frame at the same clock cannot queue a second
failure scan or change the frame selection. -/
theorem request_header_some_post {c : _root_.Link.Calls.Config} {s final : ArrayLink}
    {q : _root_.Link.Calls.State}
    {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c s q)
    (run : fictionet_layer_link.Link.request_header Mem s = ok (some header, final)) :
    fictionet_layer_link.Link.request_header Mem final = ok (some header, final) ∧
    ∃ failed, ArpFailureScan s.now 0 s final failed := by
  cases (request_header_effect Mem s (some header) final).mp run with
  | @scanned s1 s2 o due fail scan =>
  obtain ⟨scanned, failed, scannedRead, trace⟩ :=
    fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
  obtain ⟨_, q1, arp_failure_scan_runs_post⟩ := arp_failure_scan_runs trace inv rfl
  have scannedInv := arp_failure_scan_runs_post.inv
  have frame := arp_failure_scan_runs_post.frame
  have now : scanned.now = s.now := congrArg (·.now) frame
  have due' : scanned.arp_due = s.arp_due := congrArg (·.arp_due) frame
  rw [scannedRead] at fail
  have sameScan := Result.ok_injective fail
  subst s1
  obtain ⟨finalEq, headerEq, index, count, wanted, len, found⟩ := scan.ready_of_some
  rw [finalEq, headerEq]
  obtain ⟨-, -, exhausted⟩ := arp_failure_scan_finished trace
  have stopped : scanned.owed_up_len.val = 32 ∨ ∀ row ∈ scanned.neighbours.val, ¬ ArpFailureDue row scanned.now := by
    by_cases full : scanned.owed_up_len.val = 32
    · exact Or.inl full
    · right
      have cap := scannedInv.owed_up_len_le
      intro row member
      obtain ⟨j, inside, found⟩ := List.getElem_of_mem member
      rw [now]
      exact exhausted (by omega) j (Nat.zero_le _) row (List.getElem?_eq_some_iff.mpr ⟨inside, found⟩)
  have noMore := fail_due_arp_stalled scanned scanned.now
    (stopped.imp_left fun full => Nat.le_of_eq full.symm)
  have dueNow : ¬ scanned.now < scanned.arp_due := by rwa [now, due']
  refine ⟨(request_header_effect Mem scanned _ scanned).mpr
    (.scanned dueNow noMore (.ready (by rw [now]; exact wanted) len found)), failed, trace⟩

/-- What `write_request_spec` gives about `s'`, `out'`, `es`, `q'`. -/
structure WriteRequestSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (out : Slice U8) (s' : ArrayLink) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.write_request Mem s out = ok (s', out')
  out_len : out'.val.length = 60
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_out : (es.flatMap (_root_.Link.Calls.rfc c).below) = []
  above_out : (es.flatMap (_root_.Link.Calls.rfc c).above) = []
  up_out : (es.flatMap (_root_.Link.Calls.rfc c).up) = []
  down_frame : (es.flatMap (_root_.Link.Calls.rfc c).down) = [.frame (out'.val.map _root_.Link.ofWire)]
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s' q'
  nd_eq : s'.nd = s.nd
  now_eq : s'.now = s.now
  table_held : (∀ entry ∈ q.arp.table, ArpEntryHasRow s entry) →
    ∀ entry ∈ q'.arp.table, ArpEntryHasRow s' entry
  requests_recorded : ArpRequestsRecorded s q → ArpRequestsRecorded s' q'
  nd_same : (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val → q'.nd = q.nd)
  not_dad : (∀ e ∈ es, (_root_.Link.Calls.rfc c).down e ≠ [] →
      ∀ t a opts ip icmp r w, e ≠ .dadNs t a opts ip icmp r w)

theorem write_request_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (hwanted : fictionet_layer_link.Link.wanted Mem s s.now = ok idx)
    (hidx_lt : idx.val < 8) (out : Slice U8) (hout_len : out.val.length = 60) :
    ∃ s' out' es q', WriteRequestSpecPost c s q out s' out' es q' := by
  obtain ⟨idx', wanted_spec_post⟩ := wanted_spec s s.now
  have hidx' := wanted_spec_post.run
  have hok := wanted_spec_post.found
  rw [hwanted, ok.injEq] at hidx'; subst hidx'
  obtain ⟨hpos, n, hn_get, hku, hwy, htries, hspaced⟩ := hok hidx_lt
  have hne8 : idx ≠ 8#usize := fun e => by rw [e] at hidx_lt; simp at hidx_lt
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
  have hn0_eq : n0 = n := by
    simp only [Array.val_to_slice] at hn0v
    rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hidx_lt)] at hn_get
    exact hn0v.trans (Option.some.inj hn_get)
  subst n
  obtain ⟨⟨n1, back_nb⟩, hidx_mut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
  have hn1_eq : n1 = n0 := by
    simp only [Array.val_to_slice] at hn1v hn0v
    exact hn1v.trans hn0v.symm
  rw [hn1_eq] at hidx_mut
  obtain ⟨sender, hsender, hsenderv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.addresses.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice]))
  obtain ⟨sent, countRun, countValue⟩ := LinkStationSend.ok_of_spec
    (U8.add_spec (x := n0.sent) (y := 1#u8) (by scalar_tac))
  let n_new : Neighbour := { n0 with kept := .Unresolved, sent, asked := .At s.now }
  let s1_nb := arrayMutBack s.neighbours (back_nb n_new)
  let s1 : ArrayLink := { s with neighbours := s1_nb }
  let arpOut : ArpOut := { operation := 1#u16, target_link := Std.Array.repeat 6#usize 0#u8, target := n0.address, sender := sender }
  obtain ⟨out', hwa, hout'_len, hwa_bytes⟩ := write_arp_spec s1 arpOut out hout_len
  obtain ⟨due1, hdue1, -, hdue1_pos⟩ := next_arp_spec s1
  let s' : ArrayLink := { s1 with arp_due := due1 }
  have hrun : (do
    let n' ← s.neighbours.to_slice.index_usize idx
    let (s1', as_mut_back) := (s.neighbours.to_slice, arrayMutBack s.neighbours)
    let (n1', index_mut_back) ← s1'.index_mut_usize idx
    let sent ← n1'.sent + 1#u8
    let a := Std.Array.repeat 6#usize 0#u8
    let i1 ← s.addresses.to_slice.index_usize 0#usize
    let t := as_mut_back (index_mut_back { n1' with kept := .Unresolved, sent, asked := .At s.now })
    let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
      { operation := 1#u16, target_link := a, target := n'.address, sender := i1 } out
    let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
    ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out') := by
    rw [hn0, Std.bind_ok]
    change (do
      let (n1', index_mut_back) ← s.neighbours.to_slice.index_mut_usize idx
      let sent ← n1'.sent + 1#u8
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (index_mut_back { n1' with kept := .Unresolved, sent, asked := .At s.now })
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out')
    rw [hidx_mut, Std.bind_ok]
    change (do
      let counted ← n0.sent + 1#u8
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (back_nb { n0 with kept := .Unresolved, sent := counted, asked := .At s.now })
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = _
    simp only [countRun, Bind.bind, Std.bind_ok]
    change (do
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (back_nb n_new)
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out')
    rw [hsender, Std.bind_ok]
    change (do
      let out1 ← fictionet_layer_link.Link.write_arp Mem s1 arpOut out
      let i2 ← fictionet_layer_link.Link.next_arp Mem s1
      ok ({ s1 with arp_due := i2 }, out1)) = ok (s', out')
    rw [hwa, Std.bind_ok, hdue1, Std.bind_ok]
  -- Flush expired ARP table entries first, then the target's pair the cache
  -- did not keep
  have hnb8' : s.neighbours.val.length = 8 := nb_len_8 s
  have hnot_cached : ∀ m ∈ s.neighbours.val, m.kept = .Resolved → s.now.val < m.until.val →
      m.address ≠ n0.address := by
    intro m hm hmk _ haddr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj8 : j < 8 := by rw [hnb8'] at hj; exact hj
    by_cases hji : j = idx.val
    · subst hji
      have hmj : s.neighbours.val[idx.val] = n0 := by
        rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
      rw [hmj] at hmk; exact isPending_ne_resolved hku hmk
    · exact inv.nb_nodup j idx.val hj8 hidx_lt hji _ _ (List.getElem?_eq_getElem hj) hn_get
        (by rw [hmk]; decide) (isPending_ne_empty hku) haddr
  obtain ⟨es0, q0, flush_expired_with_nd_post⟩ := inv.flush_expired_with_nd
  have hruns0 := flush_expired_with_nd_post.runs
  have hsil0 := flush_expired_with_nd_post.silent
  have hclk0 := flush_expired_with_nd_post.clock_eq
  have inv0 := flush_expired_with_nd_post.inv
  have hfresh0 := flush_expired_with_nd_post.fresh
  have ndFlush := flush_expired_with_nd_post.nd_kept
  obtain ⟨esU, q1, forget_unkept_post⟩ :=
    inv0.forget_unkept n0.address hnot_cached hfresh0
  have hrunsU := forget_unkept_post.runs
  have hsilU := forget_unkept_post.quiet
  have hclkU := forget_unkept_post.clock_eq
  have ndForget := forget_unkept_post.nd_eq
  have inv1 := forget_unkept_post.inv
  have hfresh1 := forget_unkept_post.fresh
  have hnone := forget_unkept_post.spa_ne
  let es1 := es0 ++ esU
  have hruns1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 :=
    runs_append hruns0 hrunsU
  have hclk1 : q1.arp.clock = q.arp.clock := by rw [hclkU, hclk0]
  have hsil1 : ∀ e ∈ es1,
      LinkSilentAt c q.arp.clock e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact (hsil0 e h).silentAt
    · exact (hsilU e h).silentAt _
  have hq1_clk : q1.arp.clock = s.now.val := by rw [hclk1, inv.clock_eq]
  -- Build the RFC ARP request packet & Eth request
  let pkt : _root_.Link.Arp.Packet :=
    ⟨1, 0x0800, 1, s.address.val.map _root_.Link.ofWire,
      bytes4 sender, (Std.Array.repeat 6#usize 0#u8).val.map _root_.Link.ofWire, bytes4 n0.address⟩
  let r : _root_.Link.Eth.Request :=
    ⟨macOf BROADCAST, macOf s.address, none, .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes pkt)⟩
  have hbc : macOf BROADCAST = _root_.Link.Eth.broadcast := by
    rw [LinkEffect.broadcast_eq]; decide +kernel
  have hsender_mem : sender ∈ s.addresses.val.take s.addresses_len.val := by
    have hget0 : (s.addresses.val.take s.addresses_len.val)[0]? = some sender := by
      rw [List.getElem?_take_of_lt hpos, List.getElem?_eq_getElem (by rw [addrs_len_4]; decide)]
      simp only [Array.val_to_slice] at hsenderv
      rw [hsenderv]; rfl
    exact List.mem_of_getElem? hget0
  have hsender_q1 : (0x0800, bytes4 sender) ∈ q1.addrs4 := (ours_iff_mem_addrs4 inv1 sender).mpr hsender_mem
  have hn0_mem : n0 ∈ s.neighbours.val := List.mem_of_getElem? hn_get
  have huni := inv1.nb_want_unicast n0 hn0_mem hku hwy
  have hnot_in_tbl : ¬ ∃ e ∈ q1.arp.tbl, e.pro = _root_.Link.Eth.etherTypeIPv4 ∧ e.spa = bytes4 n0.address := by
    rintro ⟨e, he, -, hspa⟩
    obtain ⟨ea, hea_mem, rfl⟩ := List.mem_map.mp he
    exact hnone ea hea_mem hspa
  have hwf_pkt : _root_.Link.Arp.WellFormed pkt := by
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], by simp [pkt]⟩
    · simp [pkt, s.address.property]
    · simp [pkt, bytes4_length]
    · simp [pkt, s.address.property]
    · simp [pkt, bytes4_length]
  have heth_req : _root_.Link.Arp.EthRequestEncodes (q1.station c).st q1.arp.tbl
      _root_.Link.Eth.etherTypeIPv4 (bytes4 n0.address) pkt r (out'.val.map _root_.Link.ofWire) := by
    have hst_hw : (q1.station c).st.hw = s.address.val.map _root_.Link.ofWire := inv1.station_hw
    refine ⟨inv1.station_hrd, ⟨hnot_in_tbl, ?_, hwf_pkt⟩, ?_, ?_⟩
    · refine ⟨bytes4 sender, ?_, by simp [bytes4_length], inv1.station_hrd.symm, rfl, rfl,
        hst_hw.symm, rfl, ?_, rfl⟩
      · simpa [_root_.Link.Calls.State.station, _root_.Link.Eth.etherTypeIPv4] using hsender_q1
      · simp [pkt, hst_hw, s.address.property]
    · refine ⟨by rw [macOf_toList, hst_hw], rfl, hbc, rfl⟩
    · have hsrc_ind : _root_.Link.Eth.isGroup (macOf s.address) = false := by
        rw [← inv1.station_mac]; exact c.station.recog.station_individual
      have hlen28 : (_root_.Link.Arp.bytes pkt).length = 28 := by
        simp [_root_.Link.Arp.bytes, pkt, s.address.property, bytes4_length, _root_.Link.u16]
      have hbytes' : out'.val.map _root_.Link.ofWire =
          _root_.Link.Eth.header r ++ _root_.Link.Arp.bytes pkt ++ List.replicate 18 0 := by
        simpa [r, pkt, arpOut, s1] using hwa_bytes
      rw [hbytes']
      exact eth_encodes_arp_frame (macOf BROADCAST) (macOf s.address) hsrc_ind pkt hwf_pkt hlen28
  have hsp_app : _root_.Link.Arp.RequestSpacing
      (((q1.arp.asked.filter (·.1 = bytes4 n0.address)).map (·.2)) ++ [s.now.val]) := by
    apply request_spacing_append _ _ (inv1.asked_spacing (bytes4 n0.address))
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp_mem, hp_eq⟩ := List.mem_filter.mp hp
    have hp1 : p.1 = bytes4 n0.address := of_decide_eq_true hp_eq
    rcases inv1.asked_bound p hp_mem with ⟨m, hm_mem, hmk, hm_addr, a, hma, hpa⟩ | h1000
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      have haddr_eq : s.neighbours.val[j].address = n0.address := bytes4_inj (hm_addr.trans hp1)
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n0 := by
          rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
        rw [hmj] at hma
        rw [hma] at hspaced; omega
      · exfalso
        exact inv1.nb_nodup j idx.val hj8 hidx_lt hji _ _ (List.getElem?_eq_getElem hj) hn_get
          hmk (isPending_ne_empty hku) haddr_eq
    · exact h1000
  let ev_req : _root_.Link.Calls.Ev :=
    .station (.request s.now.val (bytes4 n0.address) pkt r (out'.val.map _root_.Link.ofWire))
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q1 with
      arp := { q1.arp with
        asked := q1.arp.asked ++ [(bytes4 n0.address, s.now.val)]
        clock := s.now.val
        unanswered := q1.arp.unanswered ++ [(bytes4 n0.address, s.now.val)] }
      nd := { q1.nd with missedDeadline := m } }
  have hstep_req : _root_.Link.Calls.Step c q1 ev_req q' := by
    refine LinkStep.station_iff.mpr ⟨q'.arp, m, { station := (LinkStationStep.request_iff.mpr { clock_le := by rw [hq1_clk], not_broadcast := bytes4_ne_broadcast huni.1, not_multicast := bytes4_not_multicast huni.2, encodes := Or.inl heth_req, spacing := hsp_app, next := rfl }), missed := hm, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
  have hs1_nb_val : s'.neighbours.val = s.neighbours.val.set idx.val n_new := by
    change (arrayMutBack s.neighbours (back_nb n_new)).val = _
    have hbn : (back_nb n_new).val = s.neighbours.val.set idx.val n_new := by
      rw [hback_nb, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val s.neighbours (back_nb n_new) (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
  have over := inv1.nb_unfailed n0 hn0_mem (isPending_ne_empty hku)
  -- the request counts for its address, and for no other
  have counted : n_new.sent.val = n0.sent.val + 1 := by
    simpa [n_new] using countValue
  have attempts : arpAttempts q'.arp.unanswered q'.failed4 (bytes4 n0.address) =
      arpAttempts q1.arp.unanswered q1.failed4 (bytes4 n0.address) ++ [(bytes4 n0.address, s.now.val)] := by
    have since : ((q1.failed4.find? fun e => e.1 == bytes4 n0.address).map Prod.snd).getD 0 ≤ s.now.val := by
      cases failure : q1.failed4.find? (fun e => e.1 == bytes4 n0.address) with
      | none => exact Nat.zero_le _
      | some old =>
        refine over old.2 ?_
        rw [← beq_iff_eq.mp (List.find?_some failure)]
        exact List.mem_of_find?_eq_some failure
    simp [q', arpAttempts, List.filter_append, since]
  have otherAsks {hop : _root_.Link.Bytes} (different : bytes4 n0.address ≠ hop) :
      ofHop q'.arp.unanswered hop = ofHop q1.arp.unanswered hop := by
    simp [q', ofHop, List.filter_append, different]
  have updatedHistory : ArpFailureAttemptHistory q' n_new := by
    refine ⟨s.now, rfl, by rw [attempts]; simp, ?_, over⟩
    rw [attempts, List.map_append, List.length_append, counted]
    refine Nat.add_le_add_right ?_ 1
    by_cases positive : 0 < n0.sent.val
    · obtain ⟨_, _, _, available, _⟩ := (inv1.nb_arp_attempts n0 hn0_mem hku).2 positive |>.2
      exact available
    · omega
  have hinv' : StateInv c s' q' :=
    (LinkStateFrame.inv_frame inv1 [.neighbours, .arpDue] [.arpAsked, .arpUnanswered, .ndMissedDeadline]
      (by frame_same [hs1_nb_val])
      (by frame_same [hq1_clk])
      (by
        state_frame_rest
        case nbNodup =>
          exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
              rw [hs1_nb_val] at hm1 hm2
              have hget1 : ∀ k (hk : k < 8) (m : Neighbour), (s.neighbours.val.set idx.val n_new)[k]? = some m →
                  ∃ m0, s.neighbours.val[k]? = some m0 ∧ (m.kept ≠ .Empty → m0.kept ≠ .Empty) ∧ m.address = m0.address := by
                intro k hk m hm
                by_cases hki : k = idx.val
                · subst hki
                  rw [List.getElem?_set_self (by rw [hnb8]; exact hk)] at hm
                  cases hm; exact ⟨n0, hn_get, fun _ => isPending_ne_empty hku, rfl⟩
                · rw [List.getElem?_set_ne (Ne.symm hki)] at hm
                  exact ⟨m, hm, id, rfl⟩
              obtain ⟨m1', hm1', hk1, ha1⟩ := hget1 i hi m1 hm1
              obtain ⟨m2', hm2', hk2, ha2⟩ := hget1 j hj m2 hm2
              rw [ha1, ha2]
              exact inv1.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 hne1) (hk2 hne2)
        case nbUnfailed =>
          intro m member used
          rw [hs1_nb_val] at member
          rcases List.mem_or_eq_of_mem_set member with old | rfl
          · exact inv1.nb_unfailed m old used
          · exact over
        case nbResolvedInTable =>
          exact fun m hm hmr hmu => by
              rw [hs1_nb_val] at hm
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
              by_cases hji : j = idx.val
              · subst hji; rw [List.getElem_set_self] at hmr; simp [n_new] at hmr
              · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                exact inv1.nb_resolved_in_table _ (List.getElem_mem hj0) hmr hmu
        case askedBound =>
          exact fun p hp => by
              rcases List.mem_append.mp hp with hp_old | hp_new
              · rcases inv1.asked_bound p hp_old with ⟨m, hm_mem, hmk, hm_addr, a, hma, hpa⟩ | h1000
                · left
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  by_cases hji : j = idx.val
                  · subst hji
                    have hmj : s.neighbours.val[idx.val] = n0 := by
                      rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
                    have hale := inv1.nb_asked_le _ hm_mem a hma
                    refine ⟨n_new, ?_, by simp [n_new], by dsimp [n_new]; rw [← hmj]; exact hm_addr, s.now, rfl, by omega⟩
                    rw [hs1_nb_val]
                    have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set]; exact hj) ∈
                        s.neighbours.val.set idx.val n_new := List.getElem_mem _
                    rwa [List.getElem_set_self] at hmem'
                  · refine ⟨s.neighbours.val[j], ?_, hmk, hm_addr, a, hma, hpa⟩
                    rw [hs1_nb_val]
                    have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈
                        s.neighbours.val.set idx.val n_new := List.getElem_mem _
                    rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr h1000
              · simp only [List.mem_singleton] at hp_new; subst hp_new
                left
                refine ⟨n_new, ?_, by simp [n_new], rfl, s.now, rfl, le_refl _⟩
                rw [hs1_nb_val]
                have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set, hnb8]; exact hidx_lt) ∈
                    s.neighbours.val.set idx.val n_new := List.getElem_mem _
                rwa [List.getElem_set_self] at hmem'
        case askedSpacing =>
          exact fun target => by
              dsimp only [q']
              rw [List.filter_append, List.map_append]
              by_cases ht : target = bytes4 n0.address
              · subst ht; simpa using hsp_app
              · have hne : ¬ (bytes4 n0.address = target) := fun e => ht e.symm
                simpa [hne] using inv1.asked_spacing target
        case nbAskedLe =>
          exact fun m hm a hma => by
              rw [hs1_nb_val] at hm
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
              by_cases hji : j = idx.val
              · subst hji; rw [List.getElem_set_self] at hma; cases hma; exact le_refl _
              · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                exact inv1.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
        case nbEmptyCleared =>
          exact fun m hm he => by
              rw [hs1_nb_val] at hm
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
              by_cases hji : j = idx.val
              · subst hji; rw [List.getElem_set_self] at he; simp [n_new] at he
              · rw [List.getElem_set_ne (Ne.symm hji)] at he ⊢
                exact inv1.nb_empty_cleared _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he
        case arpDueBound =>
          exact fun hp n member kept want =>
              (hdue1_pos hp).below n member kept want
        case nbWantUnicast =>
          exact fun m hm hmk hmw => by
              rw [hs1_nb_val] at hm
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
              by_cases hji : j = idx.val
              · subst hji
                rw [List.getElem_set_self]
                exact huni
              · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                exact inv1.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
        case nbArpUnresolvedWanted =>
          exact fun row member unresolved => by
              rw [hs1_nb_val] at member
              rcases List.mem_or_eq_of_mem_set member with old | rfl
              · exact inv1.nb_arp_unresolved_wanted row old unresolved
              · exact hwy
        case nbArpAttempts =>
          exact fun row member unresolved => by
              rw [hs1_nb_val] at member
              obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
              by_cases same : j = idx.val
              · subst j
                rw [List.getElem_set_self]
                exact ⟨by omega, fun _ => ⟨hwy, updatedHistory⟩⟩
              · rw [List.getElem_set_ne (Ne.symm same)] at unresolved ⊢
                have inside' : j < s.neighbours.val.length := by rwa [List.length_set] at inside
                let old := s.neighbours.val[j]
                have prior := inv1.nb_arp_attempts old (List.getElem_mem inside') unresolved
                refine ⟨prior.1, fun positive => ?_⟩
                obtain ⟨wanted, history⟩ := prior.2 positive
                have jWithin : j < 8 := by rwa [hnb8] at inside'
                have other := inv1.nb_nodup j idx.val jWithin hidx_lt same old n0
                  (List.getElem?_eq_getElem inside') hn_get (isPending_ne_empty unresolved) (isPending_ne_empty hku)
                exact ⟨wanted, history.congr (otherAsks fun equal => other (bytes4_inj equal).symm) rfl⟩
        case nbArpCounted =>
          rw [hs1_nb_val]
          intro address
          by_cases same : address = n0.address
          · subst same
            have here : n_new ∈ s.neighbours.val.set idx.val n_new := List.mem_set (by rw [hnb8]; exact hidx_lt) _
            refine .inr ⟨n_new, here, { unresolved := rfl, named := rfl, enough := ?_, latest := fun x member => ⟨s.now, rfl, ?_⟩ }⟩
            all_goals rw [attempts] at *
            · rw [List.length_append, counted]
              refine Nat.add_le_add_right ?_ 1
              rcases inv1.row_counts hn0_mem (isPending_ne_empty hku) with none_ | counts
              · rw [none_]; exact Nat.zero_le _
              · exact counts.enough
            · rcases List.mem_append.mp member with before | now
              · rcases inv1.row_counts hn0_mem (isPending_ne_empty hku) with none_ | counts
                · rw [none_] at before; cases before
                · obtain ⟨last, asked, past⟩ := counts.latest x before
                  exact past.trans (inv1.nb_asked_le n0 hn0_mem last asked)
              · rw [List.mem_singleton.mp now]
          · rw [arpAttempts_congr (otherAsks fun equal => same (bytes4_inj equal).symm) rfl]
            refine (inv1.nb_arp_counted address).imp_right fun ⟨row, member, counts⟩ => ⟨row, ?_, counts⟩
            obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
            have apart : idx.val ≠ j := by
              rintro rfl
              obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hn_get)
              exact same counts.named.symm
            exact List.mem_of_getElem? ((List.getElem?_set_ne apart).trans (List.getElem?_eq_getElem inside))
        case nbHoldEnds =>
          intro row member
          rw [hs1_nb_val] at member
          rcases List.mem_or_eq_of_mem_set member with old | rfl
          · exact inv1.nb_hold_ends row old
          · obtain ⟨soon, spacedBefore⟩ := inv1.nb_hold_ends n0 hn0_mem
            refine ⟨soon, fun _ _ last asked => ?_⟩
            obtain rfl := When.At.inj asked
            rw [counted]
            change n0.failed.until.val + (n0.sent.val + 1 - 1) * 1000 ≤ s.now.val + s.unreachable_ms.val
            by_cases positive : 0 < n0.sent.val
            · obtain ⟨_, before, asks, _⟩ := (inv1.nb_arp_attempts n0 hn0_mem hku).2 positive
              have := spacedBefore hku positive before asks
              rw [asks] at hspaced
              omega
            · rw [Nat.eq_zero_of_not_pos positive]
              simpa using soon
        case nbArpWaiting =>
          exact fun row member unresolved => by
              rw [hs1_nb_val] at member
              rcases List.mem_or_eq_of_mem_set member with old | rfl
              · exact inv1.nb_arp_waiting row old unresolved
              · exact fun _ entry found same => absurd same (hnone entry found)
        case nbArpCooldown =>
          intro address expiry live
          rw [hs1_nb_val]
          exact inv1.arp_cooldown_set (replacement := n_new) hn_get rfl address expiry live
        case nbUsedBound =>
          refine ⟨inv1.nb_used_bound.1, fun j hj_ge hj8 m hm => ?_⟩
          rw [hs1_nb_val] at hm
          by_cases hji : j = idx.val
          · subst hji
            have h0 := inv1.nb_used_bound.2 idx.val hj_ge hidx_lt n0 hn_get
            exact absurd h0.1 (isPending_ne_empty hku)
          · rw [List.getElem?_set_ne (Ne.symm hji)] at hm
            exact inv1.nb_used_bound.2 j hj_ge hj8 m hm
        case nbHintValid =>
          intro hnz
          obtain ⟨hlt_u, m, hget_m, hres_m, hma, hml, hmu⟩ := inv1.nb_hint_valid hnz
          refine ⟨hlt_u, m, ?_, hres_m, hma, hml, hmu⟩
          have hne_i : idx.val ≠ s.neighbour_hint.at.val := by
            intro heq
            rw [← heq, hn_get] at hget_m
            cases hget_m
            exact isPending_ne_resolved hku hres_m
          rw [hs1_nb_val, List.getElem?_set_ne hne_i]
          exact hget_m
        case owedNdRel =>
          obtain ⟨d, lv, h1, h2, h3⟩ := inv1.owed_nd_rel
          refine ⟨d, lv, h1, fun x hx => ?_,
            h3.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q', hq1_clk] using h⟩
          exact (h2 x hx).imp_right (.imp_left fun hmd => hm.mpr (Or.inl hmd))))
  refine ⟨s', out', es1 ++ [ev_req], q', { run := ?_, out_len := hout'_len, runs := .snoc hruns1 hstep_req, below_out := ?_, above_out := ?_, up_out := ?_, down_frame := ?_, time_ok := ?_, inv := hinv', nd_eq := rfl, now_eq := rfl, table_held := ?_, requests_recorded := ?_, nd_same := ?_, not_dad := ?_ }⟩
  · unfold fictionet_layer_link.Link.write_request
    rw [hwanted, Std.bind_ok, neighbours_len_eq, Std.bind_ok]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne8)]
    simp only [array_as_ref_eq, array_as_mut_eq, Std.bind_ok]
    exact hrun
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).below_nil)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).above_nil)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).up_nil)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).down_nil)]; rfl
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · rcases (hsil1 e h1).time_eq with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, inv.clock_eq])
    · simp only [List.mem_singleton] at h2; subst h2; exact Or.inr rfl
  · intro prior entry member
    change entry ∈ q1.arp.table at member
    obtain ⟨row, inside, resolved, live, address⟩ := prior entry
      (flush_expired_with_nd_post.table_sublist.subset (forget_unkept_post.table_sublist.subset member))
    obtain ⟨place, within, read⟩ := List.getElem_of_mem inside
    have rowRead : s.neighbours.val[place]? = some row :=
      (List.getElem?_eq_getElem within).trans (congrArg some read)
    have different : place ≠ idx.val := by
      intro same
      rw [same, hn_get] at rowRead
      obtain rfl := Option.some.inj rowRead
      exact isPending_ne_resolved hku resolved
    refine ⟨row, List.mem_of_getElem? (i := place) ?_, resolved, live, address⟩
    rw [hs1_nb_val, List.getElem?_set_ne (Ne.symm different)]
    exact rowRead
  · intro prior row member at_ requested
    rw [hs1_nb_val] at member
    change (bytes4 row.address, at_.val) ∈ q1.arp.asked ++ [(bytes4 n0.address, s.now.val)]
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · apply List.mem_append_left
      rw [forget_unkept_post.asked_eq, flush_expired_with_nd_post.asked_eq]
      exact prior row old at_ requested
    · change When.At s.now = .At at_ at requested
      cases requested
      exact List.mem_append_right _ (List.mem_singleton_self _)
  · intro missed overdue
    have sameNd : q1.nd = q.nd := ndForget.trans (ndFlush missed (by rwa [inv.clock_eq]))
    have clear : m = false := by
      cases value : m with
      | false => rfl
      | true =>
        exfalso
        rcases hm.mp value with old | late
        · rw [sameNd, missed] at old
          cases old
        · rw [sameNd] at late
          exact overdue late
    change { q1.nd with missedDeadline := m } = q.nd
    rw [sameNd, clear, ← missed]
  · intro event found produces t a opts ip icmp request wire same
    rcases List.mem_append.mp found with old | current
    · exact produces (hsil1 event old).down_nil
    · have value := List.mem_singleton.mp current
      rw [value] at same
      simp [ev_req] at same

end LinkLayerArp
