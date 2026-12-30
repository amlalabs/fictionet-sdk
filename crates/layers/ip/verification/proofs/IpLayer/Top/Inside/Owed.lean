import FictionetLayerIp.Groups.Host_emit_icmp_at
import IpLayer.Effect.Host.IdentificationLifetime
import IpLayer.Lemmas.Queue.TakeAt
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Error4.Message
import IpLayer.Top.Inside.Datagram
import IpLayer.Top.Inside.Event
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Runs.Counted4

/-! # A message that the host owes itself leaves

`Host::emit_icmp_at` writes the message at a place of the queue (`emit_icmp_at_leaves`). When that message is for an address of
the host and has not begun to leave on the link, it leaves for this address itself, whichever next hop it had been given: one event
of the log inside the host (`RoutedAt.emit_inside`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}
  {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {m : OwedMessage} {older newer rest : List OwedMessage} {out : Slice U8}

/-- `host'` is `host` once the message `m` left its queue at `now`, written to `out`: `rest` is owed, and the counters of
Identifications are held for the lifetime of `m`. -/
structure LeavesQueue (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64)
    (m : OwedMessage) (rest : List OwedMessage) (host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out : Slice U8) : Prop where
  host_eq : host' = { host with now := callNow now, ident4 := host'.ident4, icmp := host'.icmp }
  held : ∃ life : U64, life.val = max 120000 (max 1 host.config.reassembly_timeout_ms.val) ∧
    Left host.ident4 host'.ident4 (callNow now) life
  taken : TakenOut mem host.icmp m rest host'.icmp out

private theorem tick_forward (forward : host.now.val ≤ (callNow now).val) :
    Host.tick mem host now = ok (callNow now, { host with now := callNow now }) := by
  obtain ⟨eff, _, tick⟩ := host_tick_val mem host now
  obtain rfl : eff = callNow now := UScalar.eq_of_val_eq (by rw [tick.eff_val, ← callNow_val]; omega)
  exact tick.host_eq ▸ tick.run

/-- `Host::emit_icmp_at` takes the message at `i`. -/
theorem emit_icmp_at_leaves (laws : MemLaws mem) {i : Usize} (at_ : i.val = older.length)
    (holds : Holds mem host.icmp (older ++ m :: newer)) (places : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (forward : host.now.val ≤ (callNow now).val) (length : out.length = m.bytes.length) :
    ∃ host' out', Host.emit_icmp_at mem host now i out = ok (host', out') ∧
      LeavesQueue mem host now m (older ++ newer) host' out' := by
  obtain ⟨ring, out', run, taken⟩ := take_into_spec laws at_ holds places length
  obtain ⟨life, lifetime, lasts⟩ := identification_lifetime_spec mem { host with now := callNow now }
  obtain ⟨ident4, hold, held⟩ := left_spec host.ident4 (callNow now) life
  refine ⟨{ host with now := callNow now, ident4, icmp := ring }, out', ?_, rfl, ⟨life, lasts, held⟩, taken⟩
  unfold Host.emit_icmp_at
  rw [tick_forward forward, bind_ok]
  simp only [Std.uncurry_apply_pair, lifetime, hold, run, bind_ok]

/-- A message for the host itself is for no group, so it is ICMP. -/
theorem RoutedAt.self_message (at_ : RoutedAt mem c₀ h s st) (own : HostMessage m.bytes) {t : Nat}
    (self : st.ToSelf c₀ t (frameKey m.toFrame).destination) :
    (∃ d, Written4 d m.bytes ∧ d.header.protocol.toNat = 1 ∧ 0 < d.payload.length ∧ OwnMessage4 d.payload) ∨
      ∃ p x, Written6 p x m.bytes ∧ OwnMessage6 x := by
  cases own with
  | icmp4 written icmp some_ own => exact .inl ⟨_, written, icmp, some_, own⟩
  | icmp6 written own => exact .inr ⟨_, _, written, own⟩
  | igmp version long _ group =>
    rw [frameKey4 (f := m.toFrame) version, key4_words long] at self
    have single := at_.self_single4 self
    rw [wireDestination4_val] at single
    omega
  | mld version long _ group =>
    rw [frameKey6 (f := m.toFrame) long version, Whole.key6, IpLayerV6.destination6_eq _ long, ← wireDestination6_val] at self
    have single := at_.self_single6 self
    rw [wireDestination6_val, ← IpLayerV6.destination6_eq _ long] at single
    simp only [multicast6, destination6, slice, byteAt, List.getElem?_take, List.getElem?_drop, Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_zero, beq_eq_false_iff_ne] at single
    exact absurd group single

/-- **A message owed that is for the host itself, taken from the queue before any of it left, leaves for its own destination.** -/
theorem RoutedAt.emit_inside (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (holds : Holds mem s.host.icmp (older ++ m :: newer)) (queue : st.q.owed = (older ++ m :: newer).flatMap OwedMessage.frames)
    (before : ∀ o ∈ older, o.gone = 0 → ¬ st.ToSelf c₀ (callNow now).val (frameKey o.toFrame).destination) (start : m.gone = 0)
    (leaves : LeavesQueue mem s.host now m (older ++ newer) host' out)
    (self : st.ToSelf c₀ (callNow now).val (frameKey m.toFrame).destination) :
    ∃ taken sent4 sent6,
      let st' := { st with q := { st.q with owed := (older ++ newer).flatMap OwedMessage.frames, sent4, sent6 } }
      let ev := .inHost (callNow now).val (.out (callNow now).val { m.toFrame with nextHop := (frameKey m.toFrame).destination })
          taken
      RoutedAt mem c₀ h { s with host := host' } st' ∧ IpNativeRoutedStep c₀ st ev st' ∧
        RoutedIds c₀ st (hostIds s.host) ev st' (hostIds host') := by
  obtain ⟨at1, -⟩ := at_.ticked (tick_forward forward)
  have sound := holds.sound m (by simp)
  obtain ⟨host_eq, ⟨life, lasts, held⟩, pop⟩ := leaves
  generalize host'.ident4 = ident4, host'.icmp = ring at host_eq held pop
  subst host_eq
  have left {sent4 sent6} : RoutedAt mem c₀ h { s with host := { s.host with now := callNow now, ident4, icmp := ring } }
      { st with q := { st.q with owed := (older ++ newer).flatMap OwedMessage.frames, sent4, sent6 } } :=
    { at1 with
      inv := routedInv_frame at1.inv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .ident4] [.owed, .sent4, .sent6]
        (by ip_frame_same [pop.count_eq, pop.size_eq]) (by ip_frame_same) (by
          routed_frame_rest
          case owed => exact ⟨_, pop.holds, rfl⟩
          case owedWire =>
            refine fun g member => at_.inv.owedWire g (queue ▸ ?_)
            simp only [List.mem_flatMap, List.mem_append, List.mem_cons] at member ⊢
            grind
          case ident4Key => exact held.key.trans at_.inv.ident4Key) }
  -- What the message leaves behind, for the time of its step: no size that the host learned bounds it.
  let gone : Whole.State := { st.q with owed := [], linkMtu6 := none, paths := { st.q.paths with paths := [] } }
  let f : StackBoundary.Frame := { m.toFrame with nextHop := (frameKey m.toFrame).destination }
  let start_ : Whole.State := { gone with owed := [f] }
  have whole : laterFragment f = false := sound.own.not_later ..
  have first (datagram : IsDatagram (st.hostConfig c₀) m.toFrame m.frames) :
      st.LeavesFirst c₀ (callNow now).val (.out (callNow now).val f) start_
        ((older ++ newer).flatMap OwedMessage.frames) :=
    ⟨older.flatMap OwedMessage.frames, m.toFrame, m.frames, newer.flatMap OwedMessage.frames, by simp [queue], datagram,
      OwedMessage.fresh_frames (P := (¬ st.ToSelf c₀ (callNow now).val ·))
          (fun o inside => holds.sound o (List.mem_append_left _ inside))
        (by cases older with
          | nil => nofun
          | cons => exact fun n inside => holds.begun n (List.mem_append_left _ inside)) before, rfl, by simp⟩
  have ids {own : HostConfig} {q' : Whole.State} (mdl : own.mdl = h.host.mdl)
      (step : StepAnyIds4 own ipChoices start_ (.out (callNow now).val f) q') :
      IdsStep c₀ start_ (hostIds s.host) (.out (callNow now).val f) q'
        (hostIds { s.host with now := callNow now, ident4, icmp := ring }) :=
    .out (i' := hostIds { s.host with now := callNow now, ident4, icmp := ring }) step (mdl ▸ hostOf_mdl_pos ..) forward
      held.counters (held.until_.ge.trans' (Nat.le_max_left _ _)) (held.until_.ge.trans' (by
        rw [lasts, at_.inv.cfgEq, mdl]
        exact Nat.le_max_right _ _))
  obtain ⟨d, written, -⟩ | ⟨p, x, written, own⟩ := at_.self_message sound.own self
  · have version : byteAt m.bytes 0 / 16 = 4 := by rw [written.first]
    have four : decide (m.bytes.length ≥ 40 ∧ byteAt m.bytes 0 / 16 = 6) = false := by simp [version]
    have short : m.bytes.length ≤ 65535 := by
      have total : v4TotalLength m.bytes < 65536 := Witness.be16_lt m.bytes 2
      have := written.encodes.fields.length_eq
      omega
    have itself : frameKey m.toFrame = Whole.key4 m.bytes := frameKey4 version
    have to_ : (Whole.key4 m.bytes).destination = natBytes 4 (wireDestination4 m.bytes).val := by
      rw [key4_words (IpLayerOwedSource.encodes4_source written.encodes).1.1]
    have here := self
    rw [itself, to_] at here
    obtain ⟨-, takes, named⟩ := at1.own_inside4 (.inr rfl) here
    rw [at_.host] at named
    have direct_ : direct (insideHost (hostConfigTaking h.host (takenInside4 h.addresses4 (wireDestination4 m.bytes)))) false
        (Whole.key4 m.bytes).source (Whole.key4 m.bytes).destination = true := by
      have named : (insideHost (hostConfigTaking h.host _)).local4 _ = true := named
      simp [direct, direct4, to_, named]
    have offset := written.whole.1
    let own := owedInside (.out (callNow now).val f)
      (insideHost (hostConfigTaking h.host (takenInside4 h.addresses4 (wireDestination4 m.bytes))))
    have step : Whole.Step own ipChoices { start_ with sent4 := [] } (.out (callNow now).val f)
        { gone with sent4 := [((callNow now).val, h.host.mdl, d)] } :=
      Whole.StepOutFacts.step (rest := gone.owed) (paths := gone.paths)
        { owed_head := rfl
          fits_link := by simp only [f, four, Bool.false_eq_true, ↓reduceIte]; exact short
          fits_path := by
            simp only [f, four, Bool.false_eq_true, ↓reduceIte]
            exact short.trans_eq (ite_eq_right Bool.false_ne_true).symm
          first_hop := by
            rw [whole]
            simp only [f, four, OwedHop, Bool.false_eq_true, ↓reduceIte, itself]; exact .onLink direct_
          same_way := List.isChain_singleton _
          cache := by
            rw [whole]
            simp only [f, four, Bool.false_eq_true, ↓reduceIte, itself]
            exact ⟨rfl, rfl, rfl, fun _ old => .inl old, fun off => absurd (direct_.symm.trans off) (by simp)⟩
          next_state := by
            simp only [f, four, Bool.false_eq_true, ↓reduceIte]
            exact ⟨d, read_received written.encodes written.first,
              by simp only [offset, ↓reduceIte, List.nil_append]; exact (uniqueEach_single ..).2 (show 0 < h.host.mdl from hostOf_mdl_pos ..),
              by simp only [offset]; rfl⟩ }
    have counted := ids (own := own) rfl (.of_empty step)
    refine ⟨_, _, _, left (sent4 := st.q.sent4 ++ [((callNow now).val, h.host.mdl, d)]) (sent6 := st.q.sent6),
      ⟨at1.inv.agedLe, fun _ same => (Option.some.inj same).symm, ⟨callNow now, rfl, takes⟩, ⟨_, self, .inl ?_⟩, _,
        { gone with sent4 := st.q.sent4 ++ [((callNow now).val, h.host.mdl, d)] }, _, first (written.datagram sound start),
        ⟨_, by rw [at_.host]; exact step, rfl⟩, fun _ => rfl, rfl⟩, counted⟩
    exact congrArg (some ·.destination) (itself.trans itself.symm)
  · have encodes := written.encodes (protocolConfig6 h.host)
    have six : decide (m.bytes.length ≥ 40 ∧ byteAt m.bytes 0 / 16 = 6) = true :=
      decide_eq_true ⟨Witness.encodes6_len encodes, IpLayerOwedSource.encodes6_version encodes⟩
    have short : m.bytes.length ≤ 40 + 65535 := by
      have way := sound.way
      split at way
      · rename_i whole
        have := (at_.inv.owedWire m.toFrame (by simp [queue, OwedMessage.frames_whole whole])).1
        have := at_.inv.cfgOk.mtu_le
        omega
      · exact way.most.trans m.longest_le
    have itself : frameKey m.toFrame = Whole.key6 m.bytes := frameKey6 (of_decide_eq_true six).1 (of_decide_eq_true six).2
    have direct_ : direct (insideHost h.host) true (Whole.key6 m.bytes).source (Whole.key6 m.bytes).destination = true := by
      simp [direct, direct6, onLinkTo6, insideHost]
    let inside := owedInside (.out (callNow now).val f) (insideHost h.host)
    have step : Whole.Step inside ipChoices { start_ with sent4 := [] } (.out (callNow now).val f)
        { gone with sent4 := [], sent6 := st.q.sent6 ++ [(source6 m.bytes, destination6 m.bytes)] } :=
      Whole.StepOutFacts.step (rest := gone.owed) (paths := gone.paths)
        { owed_head := rfl
          fits_link := by simp only [f, six, ↓reduceIte]; exact short
          fits_path := by simp only [f, six, ↓reduceIte]; exact short
          first_hop := by
            rw [whole]
            simp only [f, six, OwedHop, Bool.false_eq_true, ↓reduceIte, itself]; exact .onLink direct_
          same_way := List.isChain_singleton _
          cache := by
            rw [whole]
            simp only [f, six, Bool.false_eq_true, ↓reduceIte, itself]
            exact ⟨rfl, rfl, rfl, fun _ old => .inl old, fun off => absurd (direct_.symm.trans off) (by simp)⟩
          next_state := by simp only [f, six, ↓reduceIte]; rfl }
    have counted := ids (own := inside) rfl (.of_empty step)
    refine ⟨{}, _, _, left (sent4 := st.q.sent4 ++ []) (sent6 := st.q.sent6 ++ [(source6 m.bytes, destination6 m.bytes)]),
      ⟨at1.inv.agedLe, fun _ same => (Option.some.inj same).symm, ⟨callNow now, rfl, nofun, nofun, nofun⟩, ⟨_, self, .inl ?_⟩, _,
        { gone with sent4 := st.q.sent4 ++ [], sent6 := st.q.sent6 ++ [(source6 m.bytes, destination6 m.bytes)] },
        _, first (written.datagram own sound start), ⟨_, by rw [hostConfigTaking_none, at_.host]; exact step, rfl⟩, fun _ => rfl, rfl⟩,
      counted⟩
    exact congrArg (some ·.destination) (itself.trans itself.symm)

end IpLayerTop
