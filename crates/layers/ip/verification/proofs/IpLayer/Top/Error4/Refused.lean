import IpLayer.Lemmas.V4.RefusedLost4
import IpLayer.Top.Admission.ErrorSource4
import IpLayer.Top.Error4.Unreachable
import IpLayer.Top.Form.HandBack

/-! # A transport hands an IPv4 datagram back

`RoutedInv.refused4`: what `v4::refused` owes for it is what the rules want at the host that has its destination. Before
it owes the message the host makes room for one: messages at the head of a full queue that do not fit their paths go.
Only the messages owed and the count of errors change. An error whose octets the memory refuses is lost (`RefusedLost4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

private theorem errorHop4_iff {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (own : Bool) (h : fictionet_proto_ip.ipv4.Header)
    (hop : fictionet_core.addresses.Address) : ErrorHop mem host own h hop ↔
      ∃ next, errorHop4 own view host.now h.destination h.source = some next ∧
        hop = .V4 (core.num.U32.to_be_bytes next) := by
  cases own with
  | true => simp [ErrorHop, errorHop4]
  | false =>
    simp only [ErrorHop, errorHop4, Bool.false_eq_true, ↓reduceIte, reads.next_hop4_for_run, ok.injEq, Option.map_eq_some_iff]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- The room check of a report at the host's clock: the messages `drops` went from the head, those of `left` stay. -/
private theorem room_left (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {now : U64} (clock : now = s.host.now)
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State} {drops : List StackBoundary.Frame}
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops) :
    ∃ owed, left = { q with owed } ∧ RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops owed False ∧
      (RoomOrFits mem s.host q.owed → drops = []) :=
  ⟨_, prefix_.state, prefix_.room_made inv clock, by
    cases prefix_ with
    | unneeded => exact fun _ => rfl
    | checked post => exact inv.room_none clock post⟩

/-- What `v4::refused` leaves of the host for the octets `p`, which came as `cast`: `host`. Of the messages owed the first,
`drops`, went and `left` stay; then comes the message `owe`. `cfg` is the host that has the destination of `p`. -/
structure Refused4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (cfg : HostConfig) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (p : Slice U8) (why : Refused)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe left drops : List StackBoundary.Frame) : Prop where
  run : v4.refused mem s.host now cast own p why = ok host
  room : RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left False
  has_room : RoomOrFits mem s.host q.owed → drops = []
  /-- An error goes only while the ring has room for it. -/
  free : owe = [] ∨ ({ q with owed := left } : Whole.State).messages < q.ring
  inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } { q with owed := left ++ owe }
  kept : host = { s.host with limit4 := host.limit4, icmp := host.icmp, ident4 := host.ident4 }
  ids : IpLayerId4.IdsOwe c left (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds host)
  back : HandBack4 cfg q.paths (wire p.val) (castOf cast) (handBackOf why) owe
  message : HopsBack4 c e4 e6 r4 r6 s q cfg now own p →
    RefusedMessage4 cfg r4 r6 { q with owed := left } now.val (wire p.val) (castOf cast) own s.host.limit4 host.limit4 owe

/-- **A transport hands back the octets `p`**, which came as `cast`, or from the host itself when `own`: the host owes what the rules
want, or the memory refused the error. -/
theorem RoutedInv.refused4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {now : U64} (clock : now = s.host.now)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (p : Slice U8) (why : Refused) {cfg : HostConfig}
    (class_ : ∀ h, TakenPost p h → ∃ kind,
      v4.Host.addressed4_from mem s.host h.source h.destination cast (own || s.host.config.loopback) = ok kind ∧
      (kind = .Ours ↔ Addressed4 cfg (wire p.val) (castOf cast) ∧ cfg.local4 (destination4 (wire p.val)) = true ∧
        cast ≠ .Broadcast))
    (single : ∀ h, TakenPost p h → cfg.local4 (destination4 (wire p.val)) = true → SingleHost4 e4 h.destination)
    (broadcast : ∀ a : U32, cfg.broadcast4 (natBytes 4 a.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = a.val)
    (limit : ∀ key : PathKey, key.ipv6 = false → min cfg.mtu4 (q.paths.sendLimit cfg key) = c.mtu.val) :
    (∃ host owe left drops, Refused4 mem c e4 e6 r4 r6 g4 g6 s q cfg now cast own p why host owe left drops) ∨
      ∃ host no left drops, RefusedLost4 mem c e4 e6 r4 r6 g4 g6 s q cfg now cast own p why host no left drops := by
  have counted {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State} {after : icmp.Limit}
      (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } left) (bounded : after.tokens.val ≤ 10) :
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { host with limit4 := after } } left :=
    routedInv_frame inv [.limit4] [] (by ip_frame_same) (by ip_frame_same) (by
      routed_frame_rest
      case limit4 => exact bounded)
  have nothing {ring limit4} {left drops : List StackBoundary.Frame}
      (room : RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left False)
      (has_room : RoomOrFits mem s.host q.owed → drops = [])
      (kept : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring, limit4 } } { q with owed := left })
      (run : v4.refused mem s.host now cast own p why = ok { s.host with icmp := ring, limit4 })
      (counts : ∀ past, ErrorsCounted s.host.limit4 now.val past → ErrorsCounted limit4 now.val past)
      (still : own = true → limit4 = s.host.limit4)
      (reason : _ → [] = [] → Handed4 cfg (wire p.val) → ∀ past, ErrorsCounted s.host.limit4 now.val past → _) :
      (∃ host owe left drops, Refused4 mem c e4 e6 r4 r6 g4 g6 s q cfg now cast own p why host owe left drops) ∨
        ∃ host no left drops, RefusedLost4 mem c e4 e6 r4 r6 g4 g6 s q cfg now cast own p why host no left drops :=
    .inl ⟨_, [], left, drops, {
              run, room, has_room, free := .inl rfl, inv := by simpa using kept, kept := rfl
              ids := .undrawn (.refl _) nofun, back := .inl rfl
              message := fun hops => { silent := reason hops, counted := counts, still, routed := nofun, from_ := nofun, one := Nat.zero_le _, long := absurd rfl } }⟩
  have answer := v4_refused_runs mem s.host now cast own p why
  generalize ran : v4.refused mem s.host now cast own p why = result at answer
  cases answer with
  | unread no =>
    exact nothing .nil (fun _ => rfl) inv ran (fun _ => id) (fun _ => rfl)
      fun _ _ handed => (no ⟨handed.well_formed, handed.clean⟩).elim
  | icmp is_ => exact nothing .nil (fun _ => rfl) inv ran (fun _ => id) (fun _ => rfl) fun _ _ handed => (handed.not_icmp is_).elim
  | @reported h d read other datagram length =>
  obtain ⟨kind, class_, ours⟩ := class_ h read
  have leads := errorHop4_iff inv.reads own h
  have same := datagram4_header_eq (wire p.val) read.well_formed
  have whole : wire d.val = datagram4 (wire p.val) := by
    rw [datagram, datagram4]
  have low : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
  have report := v4_report_runs (now := now) (d := d) (.V4DestinationUnreachable (unreachableCode why) .Unused) class_
    (by rw [inv.cfgEq]; omega) (absurd · other) (inv.reads.next_hop4_for_run h.destination h.source 0#u8) inv.limit4
    (t := now.val) (inv.path_room4 h.source) fun len short => inv.asks_answer (by rw [clock, callNow_val]; exact Nat.min_le_left _ _)
      now.val (short.trans (by rw [inv.cfgEq, ← inv.icmpRoom.longest (inv.ringFrozen ▸ inv.ringPos)]; exact inv.mtu_le_longest))
  -- An error that may go and has a way back goes from the destination, which the host has.
  have goes (leaves : ErrorLeaves mem s.host cast own h d) : cast = .Unicast ∧ Addressed4 cfg (wire p.val) (castOf cast) ∧
      cfg.local4 (destination4 (wire p.val)) = true :=
    have ⟨addressed, mine, _⟩ := ours.mp (Library.ok_inj (class_.symm.trans leaves.ours))
    ⟨leaves.link, addressed, mine⟩
  have to_ : destination4 (wire p.val) = natBytes 4 h.destination.val :=
    slice4_word (by have := read.well_formed.1; omega) read.destination_eq
  generalize reports : v4.report mem s.host now (cast, own) h d _ = result at report ran
  cases report with
  | silent stays =>
    refine nothing .nil (fun _ => rfl) inv ran (fun _ => id) (fun _ => rfl) fun hops _ handed _ _ => ?_
    by_cases may : kind = .Ours ∧ cast = .Unicast ∧ h.source.val / 2 ^ 24 ≠ 0 ∧ h.source.val / 2 ^ 28 ≠ 15
    swap
    · exact (refused4_not_allowed read ours (single h read) may handed).elim (.inl ∘ .inl)
        fun other => .inr (other.imp id .inl)
    by_cases first : h.fragment_offset = 0#u16
    swap
    · refine .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
      rw [same.fragment_offset, ← read.fragment_offset_eq]
      exact fun zero => first (UScalar.eq_of_val_eq zero)
    refine .inr (.inr (.inr (.inr (.inr ?_))))
    rintro ⟨hop, goes⟩
    obtain ⟨next, found, -⟩ := (hops h read (ours.mp may.1).2.1 hop).mp goes
    exact stays ⟨may.1 ▸ class_, may.2.1, may.2.2.1, may.2.2.2, first, (absurd · other), ⟨_, (leads _).mpr ⟨next, found, rfl⟩⟩⟩
  | @blocked ring left drops len leaves short room =>
    cases room with
    | full prefix_ full =>
      obtain ⟨_, rfl, made, has_room⟩ := room_left inv clock prefix_
      exact nothing made has_room (prefix_.routed_inv inv) ran (fun _ => id) (fun _ => rfl)
        fun _ _ _ _ _ => .inr (.inr (.inr (.inr (.inl full))))
    | @lost host no ring left drops lost =>
      have within : len ≤ longestError (wire p.val) := by
        have := read.well_formed.fields.total_le_len
        rw [← read.total_len_eq, wire_length] at this
        rw [longestError, ite_eq_left read.well_formed.2.1, wire_length]
        omega
      have free := lost.place inv
      obtain ⟨_, rfl, room, has_room⟩ := room_left inv clock lost.prefix_
      refine .inr ⟨host, no, _, drops, by rw [ran, lost.same], room, has_room, lost.asks within, lost.routed_inv inv, by rw [lost.same],
        fun hops => ?_⟩
      obtain ⟨rfl, addressed, mine⟩ := goes leaves
      obtain ⟨protocol, start⟩ := read.reportable other leaves.first_fragment
      have ends := handBack4_ends read leaves.source_not_zero leaves.source_not_class_e addressed broadcast (to_ ▸ mine) (single h read mine)
      obtain ⟨allowed, narrow⟩ := ends.allowed (supports := cfg.upper4) start (absurd · protocol)
      rintro ((forbidden | directed) | away | group | ⟨_, rate⟩ | full | noHop)
      · rw [to_, Bool.eq_false_iff.mpr (mt (ends.broadcastTo _).mp (single h read mine).narrow)] at forbidden
        exact allowed forbidden
      · rw [to_, addr4_natBytes, ← ends.destination_eq] at directed
        exact narrow directed
      · exact Bool.false_ne_true (away.symm.trans mine)
      · cases group
      · exact rate fun _ _ => (List.length_filter_le ..).trans (Nat.le_add_right_of_le (show 1 ≤ 9 by decide))
      · exact Nat.not_lt.mpr full free
      · obtain ⟨_, way⟩ := leaves.hop
        obtain ⟨next, found, -⟩ := (leads _).mp way
        exact noHop ⟨_, (hops h read mine _).mpr ⟨next, found, rfl⟩⟩
  | held _ out bounded room counts =>
    have counting := counted (room.routed_inv inv) bounded
    obtain _ | _ | ⟨prefix_⟩ := room
    obtain ⟨_, rfl, made, has_room⟩ := room_left inv clock prefix_
    exact nothing made has_room counting ran (fun past before => (counts past before).1)
      (fun is => nomatch out.symm.trans is)
      fun _ _ _ past before => .inr (.inr (.inr (.inl ⟨out, (counts past before).2⟩)))
  | @sent ring left drops limit4 quote cut most hop leaves way bounded room counts still cutSent quoted path fits within =>
  have kept := room.routed_inv inv
  obtain _ | _ | ⟨prefix_, free, _, room⟩ := room
  obtain ⟨left, rfl, made, has_room⟩ := room_left inv clock prefix_
  rw [inv.cfgEq] at cutSent quoted within
  rw [whole] at quoted
  obtain ⟨rfl, addressed, mine⟩ := goes leaves
  obtain ⟨next, found, rfl⟩ := (leads hop).mp way
  have from_ : source4 (wire p.val) = natBytes 4 h.source.val :=
    slice4_word (by have := read.well_formed.1; omega) read.source_eq
  have trusted : V4HeaderTrusted _ := same.well_formed.trusted
  have brief := cutSent.length_le.trans quoted.short
  have counting := counted kept bounded
  obtain ⟨host, owe, went, sent⟩ := v4_reply_to_hop inv.memLaws (host := { s.host with icmp := ring, limit4 }) inv.cfgEq (by omega)
    h.destination h.source (.V4DestinationUnreachable (unreachableCode why) .Unused) room cutSent
    (.destinationUnreachable (unreachableCode why).bv none (wire quote.val))
    ⟨by cases why <;> simp, rfl⟩ (quote_header quoted.quote trusted) (by omega) path (by omega) within next
  have ids := sent.ids kept.owed inv.ident4Key inv.nowBelowMax
  have limited : host.limit4 = limit4 := by rw [sent.kept]
  have after := sent.routed_inv (s := { s with host := { s.host with icmp := ring, limit4 } }) counting (.inr free)
  obtain ⟨-, none_⟩ | ⟨_, f, out, rfl, is, frame⟩ := sent.one fits
  · cases none_
  cases is
  obtain ⟨_, _, part⟩ := sent.part f (List.mem_singleton_self f)
  refine .inl ⟨host, [f], left, drops, {
    run := ran.trans went, room := made, has_room, free := .inr free, inv := after, kept := by rw [sent.kept]
    ids
    back := by
      cases why <;> exact handBack4_reply read other leaves.first_fragment leaves.source_not_zero
        leaves.source_not_class_e addressed broadcast (to_ ▸ mine) (single h read mine) limit inv.cfgOk.hop_limit_pos quoted
        (after.owedWire f (by simp)).1 frame
    message := fun hops => {
      silent := nofun, counted := by rw [limited]; exact counts
      still := by rw [limited]; exact still
      one := le_rfl
      long := fun _ => read.well_formed.1
      routed := List.forall_mem_singleton.mpr ⟨by rw [part.first], ?_⟩
      from_ := List.forall_mem_singleton.mpr ⟨(congrArg PathKey.source part.goes).trans to_.symm, ?_⟩ } }⟩
  · rw [part.goes, wayBack4, PathKey.v4, ← to_, ← from_]
    exact (hops h read mine _).mpr ⟨next, found, frame.next_hop⟩
  · have := frame.length_eq
    omega

end IpLayerTop
