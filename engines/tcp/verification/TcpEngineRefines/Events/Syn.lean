import TcpEngineRefines.Events.Request
import TcpEngineRefines.Events.Flush
import TcpEngineRefines.Events.Below
import TcpEngineRefines.ReportCount
import TcpEngineRefines.Send.Render
import TcpEngineRefines.Send.Ranges
import TcpEngineRefines.Send.Record
import TcpEngineRefines.DecorateFlags
import TcpEngineRefines.Starts
import TcpEngineRefines.Events.Paws
import TcpEngineSpec.Ready
import TcpEngineSpec.Agreement
import TcpEngineRefines.Contracts

/-! # The SYN (RFC 9293 sections 3.2, 3.7.1, 3.10.1 and 3.10.7; RFC 7323 section 2)

Unit T12. Both sides, over the translation:

- `syn_mss_spec`, `syn_scale_spec`: the MSS and Window Scale options of a
  segment count only on a SYN (`Segment.mss`, `Segment.windowScale`).
- `negotiate_mid`: `negotiate` is `TcpSpec.negotiate` in the middle of an
  event. It changes only the TCB. No premise.
- `take_syn_mid`: `take_syn` is the TCB `receiveSegment` builds from a SYN
  in LISTEN and SYN-SENT (`synTaken`, Contracts.lean), in the middle of an event.
- `syn_tcb_spec`: `syn_state` then `syn_sequence` give the TCB of
  `TcpSpec.startSyn`.
- `start_syn_mid`: `start_syn` is `TcpSpec.startSyn` in the middle of an
  event, for both an active and a passive open.
- `active_open_core`: the `.activeOpen` command core, in the shape of
  `CommandCore`, against the guarded core.

Every premise is a fact about the spec TCB where the SYN starts (CLOSED or
LISTEN, or LISTEN and SYN-SENT for `take_syn`), named at each theorem.
`active_open_core` takes `Ready` and two invariants `Ready` does not carry
yet: `Tcb.Opened` (in `Tcb.Carried`) and a send urgent pointer inside the
queued text before the connection holds sequence space.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The options a SYN carries -/

theorem ece_bit : ∀ x : Fin 256, ((x.val &&& 64) != 0) = x.val.testBit 6 := by decide +kernel

/-- `has(flags, ECE)` reads the ECE bit (bit 6). -/
theorem has_ece (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.ECE = ok (f.val.testBit 6) := by
  rw [flag_consts.1, has_and]
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := ece_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  rfl

/-- RFC 9293 section 3.2: the MSS option counts only on a SYN. -/
theorem syn_mss_spec (W : World B S) (p : types.Segment B) :
    ∃ o, rules.syn_mss p = ok o ∧ o.map (fun m => m.val) = (segment W.view p).mss := by
  unfold rules.syn_mss
  rw [has_syn, bind_ok]
  cases h : p.flags.val.testBit 1
  · refine ⟨none, rfl, ?_⟩
    simp [TcpSpec.Segment.mss, TcpSpec.Segment.syn, segment, flags, h]
  · refine ⟨p.options.mss, rfl, ?_⟩
    simp only [TcpSpec.Segment.mss, TcpSpec.Segment.syn, segment, flags, h, ↓reduceIte, options]
    cases hm : p.options.mss with
    | some m => simp [half]
    | none =>
      cases p.options.window_scale <;> cases p.options.timestamps <;>
        cases p.options.sack_permitted <;> by_cases hl : p.options.sack_len.val = 0 <;>
        simp [hl]

/-- RFC 7323 section 2.2: the Window Scale option counts only on a SYN. -/
theorem syn_scale_spec (W : World B S) (p : types.Segment B) :
    ∃ o, rules.syn_scale p = ok o ∧ o.map (fun m => m.val) = (segment W.view p).windowScale := by
  unfold rules.syn_scale
  rw [has_syn, bind_ok]
  cases h : p.flags.val.testBit 1
  · refine ⟨none, rfl, ?_⟩
    simp [TcpSpec.Segment.windowScale, TcpSpec.Segment.syn, segment, flags, h]
  · refine ⟨p.options.window_scale, rfl, ?_⟩
    simp only [TcpSpec.Segment.windowScale, TcpSpec.Segment.syn, segment, flags, h, ↓reduceIte,
      options]
    cases hw : p.options.window_scale with
    | some w => cases p.options.mss <;> simp [byte]
    | none =>
      cases p.options.mss <;> cases p.options.timestamps <;>
        cases p.options.sack_permitted <;> by_cases hl : p.options.sack_len.val = 0 <;>
        simp [hl]

/-- RFC 2018 section 2: SACK-Permitted in a segment's view. -/
theorem segment_sackPermitted (W : World B S) (p : types.Segment B) :
    (segment W.view p).options.contains .sackPermitted = p.options.sack_permitted := by
  simp only [segment, options]
  cases p.options.sack_permitted <;> cases p.options.timestamps <;> cases p.options.mss <;>
    cases p.options.window_scale <;> by_cases hl : p.options.sack_len.val = 0 <;> simp [hl]

/-- `65535 << shift` for a shift of at most 14 (RFC 7323 section 2.3). -/
theorem shift_window (sh : U8) (le : sh.val ≤ 14) :
    ∃ z, (65535#u64 <<< sh : Result U64) = ok z ∧ z.val = 65535 * 2 ^ sh.val := by
  obtain ⟨z, hz, hzv, -⟩ := TableProofs.ok_of_spec (U64.ShiftLeft_spec 65535#u64 sh (by omega))
  refine ⟨z, hz, ?_⟩
  have c : (65535#u64 : U64).val = 65535 := rfl
  rw [hzv, Nat.shiftLeft_eq, c]
  have hp : 2 ^ sh.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) le
  have hsz : U64.size = 18446744073709551616 := by scalar_tac
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then (ok x : Result α) else ok y) = ok (if c then x else y) := by
  split <;> rfl

/-- A shift above 14 is used as 14 (RFC 7323 section 2.3). -/
theorem cap14 (x : U8) : (if x < 14#u8 then x else 14#u8).val = min 14 x.val := by
  by_cases h : x < 14#u8
  · have hv : x.val < 14 := h
    simp only [h, ↓reduceIte]
    omega
  · have hv : ¬ x.val < 14 := h
    simp only [h, ↓reduceIte]
    have : (14#u8 : U8).val = 14 := rfl
    omega

/-! ## `negotiate` -/

/-- The TCB `negotiate` writes, from the values it computes. -/
def negotiated (tc : control.Tcb) (p : types.Segment B) (om : Option U16) (os : Option U8)
    (mss iw win : U64) :
    control.Tcb :=
  let scaling := tc.scale_enabled && os.isSome
  { tc with
    rcv_window := if tc.hold_window then 0#u64 else win
    congestion := { tc.congestion with cwnd := iw, mss, initial := iw }
    scaling
    timestamps_active := tc.timestamps_enabled && p.options.timestamps.isSome
    sack_peer := tc.sack_enabled && p.options.sack_permitted
    ecn_active := tc.ecn_enabled && p.flags.val.testBit 6 &&
      (if p.flags.val.testBit 4 then !p.flags.val.testBit 7 else p.flags.val.testBit 7)
    send_scale := if scaling then (if os.getD 0#u8 < 14#u8 then os.getD 0#u8 else 14#u8)
      else 0#u8
    receive_scale := if scaling then (if tc.offered_scale < 14#u8 then tc.offered_scale else 14#u8)
      else 0#u8
    peer_mss := om
    ts_recent := p.options.timestamps.map (fun ts => (ts.value, tc.now))
    last_peer_timestamp := p.options.timestamps.map (·.value) }

/-- RFC 9293 sections 3.2 and 3.7.1, RFC 7323 section 2.3, RFC 3168
section 6.1.1, RFC 2018 section 2 and RFC 5681 section 3.1: `negotiate`
is `TcpSpec.negotiate` with the shell's choices, in the middle of an
event. It writes only the TCB. -/
theorem negotiate_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (p : types.Segment B) :
    ∃ s', rules.Tcp.negotiate W.asRef W.asMut W.clone W.services s p = ok s' ∧
      Mid W s' a (TcpSpec.negotiate t a.choice (segment W.view p)) rel fx := by
  have r := mid.body.tcb
  obtain ⟨opts, hopts, hvopts⟩ := ip_option_bytes_spec W mid.body mid.frame.serves
  obtain ⟨om, hom, homv⟩ := syn_mss_spec W p
  obtain ⟨os, hos, hosv⟩ := syn_scale_spec W p
  let stamps : U64 :=
    if (s.tcb.timestamps_enabled && core.option.Option.is_some p.options.timestamps) = true then
      12#u64 else 0#u64
  obtain ⟨mss, hmss, hmv⟩ := effective_mss_value om s.tcb.ipv6 s.tcb.path_mtu opts stamps
  have mssSmall : mss.val ≤ 65535 := by
    rw [hmv, TcpSpec.effectiveMss]
    have : (om.map (fun m => m.val)).getD (if s.tcb.ipv6 then 1220 else 536) ≤ 65535 := by
      cases om with
      | none => split <;> simp
      | some n =>
        have := n.hBounds
        simp only [UScalarTy.numBits] at this
        simp only [Option.map_some, Option.getD_some]
        omega
    omega
  obtain ⟨iw0, hiw0, hiw0v⟩ := TableProofs.ok_of_spec (initial_window_spec mss (by omega))
  obtain ⟨iw, hiw, hiwv, -⟩ := TableProofs.ok_of_spec (pick_spec s.choice.initial_window 1#u64 iw0)
  let rs : U8 := if (s.tcb.scale_enabled && core.option.Option.is_some os) = true then
    (if s.tcb.offered_scale < 14#u8 then s.tcb.offered_scale else 14#u8) else 0#u8
  have rsle : rs.val ≤ 14 := by
    dsimp only [rs]
    split
    · split
      · rename_i h; have : s.tcb.offered_scale.val < 14 := h; omega
      · rfl
    · simp
  obtain ⟨sw, hsw, hswv⟩ := shift_window rs rsle
  obtain ⟨win, hwin, hwinv⟩ := TableProofs.ok_of_spec (min64_spec s.tcb.receive_capacity sw)
  refine ⟨{ s with tcb := negotiated s.tcb p om os mss iw win }, ?_, ?_⟩
  · unfold rules.Tcp.negotiate
    simp only [hopts, hom, hos, bind_ok, has_ece, has_cwr, has_ack, ite_ok]
    rw [hmss, bind_ok, hiw0, bind_ok, hiw, bind_ok]
    have hrs : (if (s.tcb.scale_enabled && core.option.Option.is_some os) = true then
        (if s.tcb.offered_scale < 14#u8 then s.tcb.offered_scale else 14#u8) else 0#u8) = rs := rfl
    rw [hrs]
    cases hh : s.tcb.hold_window
    · simp only [Bool.false_eq_true, ↓reduceIte, hsw, hwin, bind_ok]
      cases ht : p.options.timestamps <;> cases os <;>
        simp only [bind_ok, ite_ok, negotiated, hh, ht, rs, Option.map_none, Option.map_some,
          core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
          Option.getD_none, Option.getD_some, Bool.false_eq_true, ↓reduceIte] <;>
        simp
    · simp only [↓reduceIte]
      cases ht : p.options.timestamps <;> cases os <;>
        simp only [bind_ok, ite_ok, negotiated, hh, ht, rs, Option.map_none, Option.map_some,
          core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
          Option.getD_none, Option.getD_some, ↓reduceIte] <;>
        simp
  · have hsyn : (segment W.view p).windowScale.isSome = os.isSome := by
      rw [← hosv]; cases os <;> rfl
    have hts := segment_timestamps_eq W.view p
    have tsSome : (segment W.view p).timestamps.isSome = p.options.timestamps.isSome := by
      rw [hts]; cases p.options.timestamps <;> rfl
    have hc : (t.scaleEnabled && (segment W.view p).windowScale.isSome) =
        (s.tcb.scale_enabled && os.isSome) := by rw [r.scaleEnabled, hsyn]
    have stampv : stamps.val =
        if (t.timestampsEnabled && (segment W.view p).timestamps.isSome) = true then 12 else 0 := by
      simp only [stamps, core.option.Option.is_some, r.timestampsEnabled, tsSome]
      split <;> rfl
    have mssv : mss.val = TcpSpec.effectiveMss (segment W.view p).mss t.ipv6 t.pathMtu
        t.ipOptionBytes
        (if (t.timestampsEnabled && (segment W.view p).timestamps.isSome) = true then 12 else 0) := by
      rw [hmv, homv, r.ipv6, r.pathMtu, hvopts, stampv]
    have choiceEq : a.choice.initialWindow = s.choice.initial_window.map (·.val) := by
      rw [← mid.frame.choice]; rfl
    have iwv : iw.val = TcpSpec.pick a.choice.initialWindow 1
        (TcpSpec.initialWindow (TcpSpec.effectiveMss (segment W.view p).mss t.ipv6 t.pathMtu
          t.ipOptionBytes
          (if (t.timestampsEnabled && (segment W.view p).timestamps.isSome) = true then 12 else 0))) := by
      rw [hiwv, hiw0v, mssv, choiceEq]; rfl
    have rsv : rs.val = (TcpSpec.negotiate t a.choice (segment W.view p)).receiveScale := by
      simp only [rs, TcpSpec.negotiate, hc, core.option.Option.is_some]
      by_cases hb : (s.tcb.scale_enabled && os.isSome) = true
      · simp only [hb, ↓reduceIte]; rw [cap14, r.offeredScale]
      · simp only [hb, ↓reduceIte, Bool.false_eq_true]; rfl
    have r' : TcbRel (negotiated s.tcb p om os mss iw win)
        (TcpSpec.negotiate t a.choice (segment W.view p)) :=
      { r with
        rcvWindow := by
          have hr := rsv
          simp only [TcpSpec.negotiate] at hr ⊢
          simp only [negotiated, r.holdWindow]
          cases t.holdWindow
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hwinv, hswv, hr, r.receiveCapacity]
          · rfl
        congestion := by
          simp only [negotiated, TcpSpec.negotiate, ← r.congestion, cong, mssv, iwv]
        scaling := by simp only [negotiated, TcpSpec.negotiate, hc]
        timestampsActive := by
          simp only [negotiated, TcpSpec.negotiate, r.timestampsEnabled, tsSome]
        sackPeer := by
          simp only [negotiated, TcpSpec.negotiate, r.sackEnabled, segment_sackPermitted]
        ecnActive := by
          simp only [negotiated, TcpSpec.negotiate, r.ecnEnabled, TcpSpec.Segment.ack, segment,
            flags]
          by_cases h4 : p.flags.val.testBit 4 = true <;> simp [h4]
        sendScale := by
          simp only [negotiated, TcpSpec.negotiate, hc]
          by_cases hb : (s.tcb.scale_enabled && os.isSome) = true
          · simp only [hb, ↓reduceIte]; rw [cap14, ← hosv]; cases os <;> rfl
          · simp only [hb, ↓reduceIte, Bool.false_eq_true]; rfl
        receiveScale := rsv
        peerMss := homv
        tsRecent := by
          simp only [negotiated, TcpSpec.negotiate, hts, r.now.symm]
          cases p.options.timestamps <;> rfl
        lastPeerTimestamp := by
          simp only [negotiated, TcpSpec.negotiate, hts]
          cases p.options.timestamps <;> rfl }
    have k : Keeps t (TcpSpec.negotiate t a.choice (segment W.view p)) := by
      constructor <;> rfl
    exact mid_tcb mid r' k (SendShape.keep k rfl)

/-! ## `take_syn` -/

/-- Cloning octets keeps what they show and their length. -/
theorem octets_clone_spec (W : World B S) (o : byte_stream.octets.Octets B) :
    ∃ o', byte_stream.octets.Octets.Insts.CoreCloneClone.clone W.clone o = ok o' ∧
      octets W.view o' = octets W.view o ∧ OctetsProofs.length o' = OctetsProofs.length o := by
  cases o with
  | Range x =>
    obtain ⟨b', hb, hv⟩ := W.cloned x.bytes
    refine ⟨.Range { bytes := b', start := x.start, «end» := x.end }, ?_, ?_, rfl⟩
    · simp [byte_stream.octets.Octets.Insts.CoreCloneClone.clone,
        piece.Piece.Insts.CoreCloneClone.clone, hb, lift]
    · simp only [octets, hv]
  | Short x =>
    exact ⟨.Short x, by simp [byte_stream.octets.Octets.Insts.CoreCloneClone.clone,
      byte_stream.octets.Short.Insts.CoreCloneClone.clone], rfl, rfl⟩

/-- Cloning a segment keeps its view and an exact payload. -/
theorem segment_clone_spec (W : World B S) (p : types.Segment B) :
    ∃ p', types.Segment.Insts.CoreCloneClone.clone W.clone p = ok p' ∧
      segment W.view p' = segment W.view p ∧
      (PayloadExact W.view p.payload → PayloadExact W.view p'.payload) := by
  obtain ⟨f, hf, hfv, hfl⟩ := octets_clone_spec W p.payload.first
  obtain ⟨g, hg, hgv, hgl⟩ := octets_clone_spec W p.payload.second
  refine ⟨{ p with payload := { first := f, second := g } }, ?_, ?_, ?_⟩
  · simp [types.Segment.Insts.CoreCloneClone.clone, types.Payload.Insts.CoreCloneClone.clone,
      types.Options.Insts.CoreCloneClone.clone, hf, hg, lift]
  · simp only [segment, payload, hfv, hgv]
  · intro ⟨e1, e2, e3⟩
    refine ⟨?_, ?_, ?_⟩
    · show (OctetsProofs.length f).val = (octets W.view f).length
      rw [hfl, hfv]; exact e1
    · show (OctetsProofs.length g).val = (octets W.view g).length
      rw [hgl, hgv]; exact e2
    · show (payload W.view { first := f, second := g }).length ≤ Usize.max
      simp only [payload, hfv, hgv]; exact e3


/-- RFC 9293 sections 3.10.7.2 and 3.10.7.3: `take_syn` is `synTaken` in
the middle of an event. The receive window restarts after the SYN; no
text was ready or held and the peer's FIN not taken (`Tcb.PhaseWf` before
ESTABLISHED, `Tcb.Opened`). -/
theorem take_syn_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (p : types.Segment B) (exact : PayloadExact W.view p.payload)
    (noFin : t.peerFin = false) (phase : t.ready = [] ∧ t.held = []) :
    ∃ s', rules.Tcp.take_syn W.asRef W.asMut W.clone W.services s p = ok s' ∧
      Mid W s' a (synTaken t a.choice (segment W.view p)) rel fx := by
  obtain ⟨s1, h1, m1⟩ := negotiate_mid W mid p
  have r1 := m1.body.tcb
  have recv := m1.frame.recv
  obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec receive_base_spec
  have sq := p.seq.hBounds
  have wn := p.window.hBounds
  simp only [UScalarTy.numBits] at sq wn
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (U64.add_spec (x := b)
    (y := UScalar.cast .U64 p.seq) (by simp only [U32.cast_U64_val_eq]; scalar_tac))
  obtain ⟨nx, hnx, hnxv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := i2) (y := 1#u64)
    (by simp only [U32.cast_U64_val_eq] at hi2v; scalar_tac))
  have nxv : nx.val = 2 ^ 32 + p.seq.val + 1 := by
    rw [hnxv, hi2v, hbv, U32.cast_U64_val_eq]; rfl
  have w := m1.body.window
  obtain ⟨wn', hwn, sh', re', rd', nx', hd'⟩ := reset_refines s1.window w.shape w.runs nx
    (by rw [nxv]; scalar_tac)
  obtain ⟨p', hp', hpv, hpe⟩ := segment_clone_spec W p
  let tc : control.Tcb := { s1.tcb with
    rcv_next := nx, snd_window := UScalar.cast .U64 p.window, snd_wl1 := i2,
    max_window := UScalar.cast .U64 p.window }
  refine ⟨{ s1 with tcb := tc, window := wn', retained_syn := some p' }, ?_, ?_⟩
  · unfold rules.Tcp.take_syn
    simp only [h1, bind_ok, lift, hb, hi2, hnx, hwn, hp']
    rfl
  · have seqv : ((segment W.view p).seq.toNat : Int) = p.seq.val := by
      simp [segment, TcpSpec.Segment.seq, seq]
    have winv : (segment W.view p).window = p.window.val := by
      simp [segment, TcpSpec.Segment.window, half]
    have r2 : TcbRel tc (synTaken t a.choice (segment W.view p)) :=
      { r1 with
        rcvNext := by
          show ((nx.val : Nat) : Int) = _ + 2 ^ 32
          rw [nxv]; simp only [synTaken, seqv]; push_cast; ring
        sndWindow := by
          show (UScalar.cast .U64 p.window).val = _
          rw [U16.cast_U64_val_eq]; simp only [synTaken, winv]
        sndWl1 := by
          show ((i2.val : Nat) : Int) = _ + 2 ^ 32
          rw [hi2v, hbv, U32.cast_U64_val_eq]; simp only [synTaken]
          rw [seqv]; push_cast; ring
        maxWindow := by
          show (UScalar.cast .U64 p.window).val = _
          rw [U16.cast_U64_val_eq]; simp only [synTaken, winv] }
    have o := m1.outlets
    have f := m1.frame
    have bd := m1.body.board
    exact
      { body :=
          { m1.body with
            tcb := r2
            window := ⟨sh', re',
              by rw [nx', nxv]; simp only [synTaken, TcpSpec.negotiate, noFin, seqv]; push_cast; ring,
              by rw [rd']; simp only [synTaken, TcpSpec.negotiate, phase.1],
              by rw [hd']; simp only [synTaken, TcpSpec.negotiate, phase.2]; exact List.Perm.refl _⟩
            board := ⟨bd.words, bd.span, bd.una, bd.marked, bd.clear, bd.count⟩
            send := by
              obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := m1.body.send
              exact ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩
            retained := by simp only [synTaken, Option.map_some, hpv]
            retainedExact := fun x hx => by cases hx; exact hpe exact }
        outlets := ⟨o.ip, o.user⟩
        frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
          f.deferFits⟩
        staged := m1.staged
        releasing := m1.releasing
        released := m1.released
        owed := m1.owed }

/-! ## `syn_state` and `syn_sequence` -/

/-- RFC 9293 section 3.7.5: the largest window, `65535 << 14`. -/
theorem largest_window_spec : control.LARGEST_WINDOW ⦃ w => w.val = TcpSpec.largestWindow ⦄ := by
  unfold control.LARGEST_WINDOW
  step*
  simp_all [U64.size, U64.numBits, TcpSpec.largestWindow]

/-- The shift an active open offers its whole buffer with (RFC 7323
section 2.3). -/
def openShift (tc : control.Tcb) : U8 :=
  if tc.scale_enabled then (if tc.offered_scale < 14#u8 then tc.offered_scale else 14#u8) else 0#u8

/-- The TCB `syn_state` then `syn_sequence` write, from the values they
compute: `base` is `RECEIVE_BASE`, `next` is ISS + 1, `win` the window an
active open offers, `largest` the largest window, `up` the moved send
urgent pointer and `fresh` a new estimator. -/
def synTcb (tc : control.Tcb) (passive : Bool) (base iss next win largest : U64) (up : Option U64)
    (fresh : rtt.Tcp) : control.Tcb :=
  { tc with
    rcv_next := if passive then tc.rcv_next else base
    snd_window := if passive then tc.snd_window else 0#u64
    rcv_window := if tc.hold_window then 0#u64 else if passive then tc.rcv_window else win
    max_rcv_right := if passive then tc.rcv_next else base
    last_ack_sent := if passive then tc.rcv_next else base
    snd_wl1 := if passive then tc.snd_wl1 else base
    snd_wl2 := if passive then tc.snd_wl2 else 0#u64
    state := if passive then .SynReceived else .SynSent
    passive
    scaling := tc.scaling && passive
    timestamps_active := tc.timestamps_active && passive
    sack_peer := tc.sack_peer && passive
    sack_reported := false
    ecn_active := tc.ecn_active && passive
    send_scale := if passive then tc.send_scale else 0#u8
    receive_scale := if passive then tc.receive_scale else 0#u8
    max_window := if passive then tc.max_window else 0#u64
    peer_mss := if passive then tc.peer_mss else none
    ts_recent := if passive then tc.ts_recent else none
    echo_ce := false
    cwr_pending := false
    sack_trigger := none
    sack_history_len := 0#usize
    snd_una := iss
    snd_next := next
    congestion := { tc.congestion with
      ssthresh := largest, duplicate_acks := 0#u64, fast_recovery := false,
      timeout_recovery := false, limited_sent := 0#u64, limited_allowance := 0#u64,
      bytes_acked := 0#u64 }
    syn_retransmitted := false
    iss
    snd_up := up
    last_sent_at := tc.now
    timing := some { start := iss, stop := next, sent_at := tc.now }
    rtt := fresh
    congestion_end := iss }

/-- RFC 9293 sections 3.10.1 and 3.10.7.2, RFC 7323 section 2.3, RFC 6298
sections 2.1 and 3, RFC 5681 section 3.1: `syn_state` then `syn_sequence`
is the TCB of `TcpSpec.startSyn`. The send urgent pointer, when set, lies
in the queued text (`up`), so it moves with SND.NXT. -/
theorem syn_tcb_spec (tc : control.Tcb) {t : TcpSpec.Tcb} (r : TcbRel tc t) (passive : Bool)
    (iss : U64) (cycle : iss.val < 2 ^ 33)
    (up : ∀ u, t.sndUp = some u → t.sndNext ≤ u ∧ u ≤ t.sndNext + (t.unsent.length : Int))
    (small : t.unsent.length < 2 ^ 40) :
    ∃ x tc', rules.syn_state tc passive = ok x ∧ rules.syn_sequence x iss tc.now = ok tc' ∧
      TcbRel tc' (TcpSpec.startSyn t iss.val passive).1 := by
  obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec receive_base_spec
  obtain ⟨lw, hlw, hlwv⟩ := TableProofs.ok_of_spec largest_window_spec
  have shle : (openShift tc).val ≤ 14 := by
    unfold openShift
    split
    · split
      · rename_i h; have : tc.offered_scale.val < 14 := h; omega
      · rfl
    · simp
  obtain ⟨sw, hsw, hswv⟩ := shift_window (openShift tc) shle
  obtain ⟨win, hwin, hwinv⟩ := TableProofs.ok_of_spec (min64_spec tc.receive_capacity sw)
  obtain ⟨nx, hnx, hnxv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := iss) (y := 1#u64)
    (by scalar_tac))
  obtain ⟨fresh, hfresh, hfv⟩ := TableProofs.ok_of_spec
    (RttProofs.tcp_new_spec tc.rtt_config r.rtt.valid)
  -- The send urgent pointer, moved by the SYN.
  have hup : ∃ o, (match tc.snd_up with
      | none => ok none
      | some u => do
        let i ← control.sub0 u tc.snd_next
        let i1 ← i + iss
        let i2 ← i1 + 1#u64
        ok (some i2) : Result (Option U64)) = ok o ∧
      ∀ p, (TcpSpec.startSyn t iss.val passive).1.sndUp = some p ↔ ∃ x, o = some x ∧ spos x p := by
    have hsu := r.sndUp
    cases hu : tc.snd_up with
    | none =>
      refine ⟨none, rfl, fun p => ?_⟩
      have : t.sndUp = none := by
        cases ht : t.sndUp with
        | none => rfl
        | some v => obtain ⟨x, hx, -⟩ := (hsu v).mp ht; rw [hu] at hx; cases hx
      simp [TcpSpec.startSyn, this]
    | some x =>
      have hx : t.sndUp = some (x.val : Int) := (hsu _).mpr ⟨x, hu, rfl⟩
      obtain ⟨lo, hi⟩ := up _ hx
      have hn : (tc.snd_next.val : Int) = t.sndNext := r.sndNext
      obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (sub0_spec x tc.snd_next)
      obtain ⟨e1, he1, he1v⟩ := TableProofs.ok_of_spec (U64.add_spec (x := d) (y := iss)
        (by rw [hdv]; scalar_tac))
      obtain ⟨e2, he2, he2v⟩ := TableProofs.ok_of_spec (U64.add_spec (x := e1) (y := 1#u64)
        (by rw [he1v, hdv]; scalar_tac))
      refine ⟨some e2, by simp only [hd, he1, he2, bind_ok], fun p => ?_⟩
      simp only [TcpSpec.startSyn, hx, Option.map_some, Option.some.injEq, spos]
      have : (e2.val : Int) = (x.val : Int) - t.sndNext + ((iss.val : Int) + 1) := by
        have le : tc.snd_next.val ≤ x.val := by omega
        have h2 : e2.val = x.val - tc.snd_next.val + iss.val + 1 := by
          rw [he2v, he1v, hdv]; rfl
        rw [h2]
        omega
      constructor
      · intro h; exact ⟨e2, rfl, by rw [this, ← h]⟩
      · rintro ⟨y, hy, hyp⟩; cases hy; rw [← hyp, this]
  obtain ⟨o, ho, hov⟩ := hup
  let x1 : control.Tcb := { tc with
    rcv_next := if passive then tc.rcv_next else b
    snd_window := if passive then tc.snd_window else 0#u64
    rcv_window := if tc.hold_window then 0#u64 else if passive then tc.rcv_window else win
    max_rcv_right := if passive then tc.rcv_next else b
    last_ack_sent := if passive then tc.rcv_next else b
    snd_wl1 := if passive then tc.snd_wl1 else b
    snd_wl2 := if passive then tc.snd_wl2 else 0#u64
    state := if passive then .SynReceived else .SynSent
    passive
    scaling := tc.scaling && passive
    timestamps_active := tc.timestamps_active && passive
    sack_peer := tc.sack_peer && passive
    sack_reported := false
    ecn_active := tc.ecn_active && passive
    send_scale := if passive then tc.send_scale else 0#u8
    receive_scale := if passive then tc.receive_scale else 0#u8
    max_window := if passive then tc.max_window else 0#u64
    peer_mss := if passive then tc.peer_mss else none
    ts_recent := if passive then tc.ts_recent else none
    echo_ce := false
    cwr_pending := false
    sack_trigger := none
    sack_history_len := 0#usize }
  have hsw' : (65535#u64 <<< (if tc.scale_enabled = true then
      (if tc.offered_scale < 14#u8 then tc.offered_scale else 14#u8) else 0#u8) : Result U64) =
      ok sw := hsw
  have e1 : rules.syn_state tc passive = ok x1 := by
    cases passive <;> cases hh : tc.hold_window <;>
      simp only [rules.syn_state, hb, hsw', hwin, hh, ite_ok, bind_ok,
        Bool.false_eq_true, ↓reduceIte, x1] <;> rfl
  have e2 : rules.syn_sequence x1 iss tc.now = ok (synTcb tc passive b iss nx win lw o fresh) := by
    unfold rules.syn_sequence
    simp only [x1]
    revert ho
    cases tc.snd_up <;> intro ho <;> dsimp only at ho ⊢ <;>
      rw [ho, bind_ok, hnx, bind_ok, hfresh, bind_ok, hlw, bind_ok] <;> rfl
  refine ⟨x1, synTcb tc passive b iss nx win lw o fresh, e1, e2, ?_⟩
  have now : tc.now.val = t.now := r.now
  have nxv : (nx.val : Int) = (iss.val : Int) + 1 := by rw [hnxv]; rfl
  have hbI : (b.val : Int) = 0 + 2 ^ 32 := by rw [hbv]; norm_num
  obtain ⟨f2, hf2, hbd⟩ := TableProofs.ok_of_spec
    (RttProofs.tcp_bounds tc.rtt_config r.rtt.valid).1
  rw [hfresh] at hf2
  simp only [ok.injEq] at hf2
  subst hf2
  have hest := congrArg RttSpec.FiniteTcp.State.estimate hfv
  have hrto := congrArg RttSpec.FiniteTcp.State.rto hfv
  have hshort := congrArg RttSpec.FiniteTcp.State.shortSynTimeout hfv
  simp only [RttProofs.tcp, RttSpec.FiniteTcp.initial, RttProofs.config] at hest hrto hshort
  have rr := r.rtt
  have rtt' : RttRel fresh tc.rtt_config tc.ceiling (TcpSpec.startSyn t iss.val passive).1.rtt
      (TcpSpec.startSyn t iss.val passive).1.synRetransmitted
      (TcpSpec.startSyn t iss.val passive).1.state :=
    { valid := rr.valid
      bounded := hbd
      estimate := by simp only [TcpSpec.startSyn]; exact hest
      rto := by
        simp only [TcpSpec.startSyn]
        rw [hrto, r.rttInitial.symm]
        have : tc.rtt_config.initial_rto.val < 2 ^ 64 := by scalar_tac
        simp only [RttSpec.clockLimit]
        omega
      granularity := rr.granularity
      minimum := rr.minimum
      maximum := rr.maximum
      ceiling := rr.ceiling
      shortSyn := fun h => by rw [hshort] at h; cases h
      synPending := fun h => by simp [TcpSpec.startSyn] at h }
  exact
    { r with
      sndUna := by simp only [synTcb, TcpSpec.startSyn, spos]
      sndNext := by simp only [synTcb, TcpSpec.startSyn, spos]; exact nxv
      rcvNext := by
        cases passive
        · simp only [synTcb, TcpSpec.startSyn, rpos]; exact hbI
        · exact r.rcvNext
      rcvWindow := by
        simp only [synTcb, TcpSpec.startSyn, r.holdWindow]
        cases t.holdWindow
        · cases passive
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hwinv, hswv, r.receiveCapacity]
            unfold openShift
            rw [r.scaleEnabled]
            cases t.scaleEnabled
            · simp
            · simp only [↓reduceIte]; rw [cap14, r.offeredScale]
          · exact r.rcvWindow
        · rfl
      maxRcvRight := by
        cases passive
        · simp only [synTcb, TcpSpec.startSyn, rpos]; exact hbI
        · exact r.rcvNext
      lastAckSent := by
        cases passive
        · simp only [synTcb, TcpSpec.startSyn, rpos]; exact hbI
        · exact r.rcvNext
      sndWl1 := by
        cases passive
        · simp only [synTcb, TcpSpec.startSyn, rpos]; exact hbI
        · exact r.sndWl1
      sndWl2 := by
        cases passive
        · simp only [synTcb, TcpSpec.startSyn, spos]; rfl
        · exact r.sndWl2
      sndWindow := by cases passive <;> [rfl; exact r.sndWindow]
      congestion := by
        simp only [synTcb, TcpSpec.startSyn, ← r.congestion, cong, hlwv]; rfl
      state := by cases passive <;> rfl
      passive := rfl
      scaling := by
        simp only [synTcb, TcpSpec.startSyn, r.scaling, Bool.and_comm]
      timestampsActive := by
        simp only [synTcb, TcpSpec.startSyn, r.timestampsActive, Bool.and_comm]
      sackPeer := by simp only [synTcb, TcpSpec.startSyn, r.sackPeer, Bool.and_comm]
      sackReported := rfl
      ecnActive := by simp only [synTcb, TcpSpec.startSyn, r.ecnActive, Bool.and_comm]
      synRetransmitted := rfl
      sendScale := by cases passive <;> [rfl; exact r.sendScale]
      receiveScale := by cases passive <;> [rfl; exact r.receiveScale]
      iss := by simp only [synTcb, TcpSpec.startSyn, spos]
      maxWindow := by cases passive <;> [rfl; exact r.maxWindow]
      peerMss := by cases passive <;> [rfl; exact r.peerMss]
      sndUp := hov
      lastSentAt := now
      timing := by simp only [synTcb, TcpSpec.startSyn, Option.map_some, timed, now, hnxv]; rfl
      rtt := rtt'
      tsRecent := by cases passive <;> [rfl; exact r.tsRecent]
      echoCe := rfl
      cwrPending := rfl
      congestionEnd := by simp only [synTcb, TcpSpec.startSyn, spos]
      sackTrigger := by intro p; simp [synTcb, TcpSpec.startSyn]
      sackHistoryLen := by simp [synTcb]
      sackHistory := by simp [synTcb, TcpSpec.startSyn] }

/-! ## `start_syn` -/

/-- The SYN `start_syn` queues and renders. -/
def synEntry (iss now : U64) : send.Sent :=
  { send.Sent.EMPTY with start := iss, syn := true, first_sent_at := now, sent_at := now }

/-- RFC 9293 sections 3.10.1 and 3.10.7.2: `start_syn` is `TcpSpec.startSyn`
in the middle of an event: the TCB of a new incarnation, the SYN as the
only entry of the retransmission queue, the queued text kept after it,
the scoreboard cleared, an active open's receive window restarted, and
"path discovery" then the SYN staged.

It runs where the connection holds no sequence space yet (CLOSED or
LISTEN), so the premises are facts of such a TCB: no FIN taken
(`Tcb.Opened`), no text ready or held (`Tcb.PhaseWf`), an empty
retransmission queue (`SendReach.Side.idle`), the queued text within the
send buffer (`Side.room`, `Positions.sendCapacity`), a send urgent pointer
inside the queued text, and a receive shift of at most 14
(`Positions.scale`). -/
theorem start_syn_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (room : fx.length + 2 ≤ 24) (iss : U64) (cycle : iss.val < 2 ^ 33) (passive : Bool)
    (opening : TcpSpec.holdsSequence t.state = false) (noFin : t.peerFin = false)
    (phase : t.ready = [] ∧ t.held = []) (idle : t.outstanding = [])
    (small : t.unsent.length < 2 ^ 40)
    (up : ∀ u, t.sndUp = some u → t.sndNext ≤ u ∧ u ≤ t.sndNext + (t.unsent.length : Int))
    (scale : t.receiveScale ≤ 14) :
    ∃ s', rules.Tcp.start_syn W.asRef W.asMut W.clone W.services s iss passive = ok s' ∧
      Mid W s' a (TcpSpec.startSyn t iss.val passive).1 rel
        (fx ++ (TcpSpec.startSyn t iss.val passive).2) := by
  have b := mid.body
  have r := b.tcb
  have f := mid.frame
  have o := mid.outlets
  have now : s.tcb.now.val = t.now := r.now
  obtain ⟨x1, tc', h1, h2, r'⟩ := syn_tcb_spec s.tcb r passive iss cycle up small
  let u := (TcpSpec.startSyn t iss.val passive).1
  -- The receive window: kept by a passive open, restarted by an active one.
  have hw : ∃ w', (if passive = true then ok s.window else do
      let i ← control.RECEIVE_BASE
      receive.Window.reset s.window i) = ok w' ∧ WindowView w' u := by
    have w := b.window
    cases passive
    · obtain ⟨bb, hbb, hbbv⟩ := TableProofs.ok_of_spec receive_base_spec
      obtain ⟨wn, hwn, sh', re', rd', nx', hd'⟩ := reset_refines s.window w.shape w.runs bb
        (by have := f.recv; rw [hbbv]; scalar_tac)
      refine ⟨wn, by simp only [Bool.false_eq_true, ↓reduceIte, hbb, bind_ok, hwn], ?_⟩
      exact ⟨sh', re', by rw [nx', hbbv]; simp [u, TcpSpec.startSyn, noFin],
        by rw [rd']; simp [u, TcpSpec.startSyn, phase.1],
        by rw [hd']; simp only [u, TcpSpec.startSyn, phase.2]; exact List.Perm.refl _⟩
    · refine ⟨s.window, rfl, ?_⟩
      exact ⟨w.shape, w.runs, w.next, w.ready, w.held⟩
  obtain ⟨wn, hwn, wv⟩ := hw
  -- The scoreboard: no bit set.
  have bd := b.board
  obtain ⟨pb, hpb, pw, pc, pclear⟩ := board_clear_spec s.peer bd.words bd.count
  -- The retained text from ISS + 1, and the SYN as the only queue entry.
  obtain ⟨nx, hnx, hnxv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := iss) (y := 1#u64)
    (by scalar_tac))
  have nxv : nx.val = iss.val + 1 := by rw [hnxv]; rfl
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b.send
  obtain ⟨rg, hrg, rv', rgg⟩ := ranges_rebase_spec W s.ranges base text rv nx
  obtain ⟨q1, hq1, qv1, -⟩ := sent_clear_spec s.sent sv.head (nx.val : Int) text
  have q1len : q1.len.val = 0 := by
    unfold send.SentRing.clear at hq1; simp only [ok.injEq] at hq1; rw [← hq1]; rfl
  let sp : TcpSpec.Sent := { start := iss.val, syn := true, firstSentAt := t.now, sentAt := t.now }
  have hrel : SentRel (nx.val : Int) text (synEntry iss s.tcb.now) sp :=
    { start := rfl
      syn := rfl
      fin := by simp [synEntry, send.Sent.EMPTY, sp]
      psh := by simp [synEntry, send.Sent.EMPTY, sp]
      len := by simp [synEntry, send.Sent.EMPTY, sp]
      data := by simp [synEntry, send.Sent.EMPTY, sp]
      retained := by simp [textStart, synEntry, nxv]
      firstSentAt := now
      sentAt := now
      transmissions := by simp [synEntry, send.Sent.EMPTY, sp]
      timeoutSent := by simp [synEntry, send.Sent.EMPTY, sp]
      probe := by simp [synEntry, send.Sent.EMPTY, sp]
      probeMtu := by simp [synEntry, send.Sent.EMPTY, sp] }
  obtain ⟨pushed, q2, hq2, hpushed, hqv2, -⟩ := sent_push_back_spec q1 (nx.val : Int) text [] []
    qv1 (synEntry iss s.tcb.now) sp hrel (by simp [synEntry, send.Sent.EMPTY])
  have pushedT : pushed = true := hpushed.mpr (by rw [q1len]; have := sv.head; omega)
  have qv2 := hqv2 pushedT
  -- The relation after the TCB and the send side are written.
  have textU : text = t.unsent := by rw [htext, idle]; rfl
  have finNone : t.finSeq = none := shape.quiet opening
  let s1 := { s with tcb := tc', sent := q2, ranges := rg, window := wn, peer := pb }
  have m1 : Mid W s1 a u rel fx :=
    { body :=
        { tcb := r'
          window := wv
          send := ⟨(nx.val : Int), text, rv', by simpa [u, TcpSpec.startSyn, liveStamps] using qv2,
            hu, hu2, by simp [u, TcpSpec.startSyn, textU],
            { cursor := fun _ => by
                simp only [u, TcpSpec.startSyn, finNone, Option.isSome_none, Bool.false_eq_true,
                  ↓reduceIte, add_zero, textU, nxv]
                push_cast; ring
              packed := by
                simp only [u, TcpSpec.startSyn, Packed, ↓reduceIte, nxv]
                refine ⟨by push_cast; ring, fun h => absurd rfl h, trivial⟩
              fin := fun h => by simp [u, TcpSpec.startSyn, finNone] at h
              quiet := fun h => by
                cases passive <;> simp [u, TcpSpec.startSyn, TcpSpec.holdsSequence] at h }⟩
          gather := by rw [rgg]; exact b.gather
          board := board_clear_view pw pc pclear
            (by have := b.sackFits; simp only [u, TcpSpec.startSyn]; omega)
            (by simp only [u, TcpSpec.startSyn]; omega)
            (by simp [u, TcpSpec.currentBoard, TcpSpec.startSyn])
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          retained := b.retained
          retainedExact := b.retainedExact
          options := b.options
          sentCapacity := b.sentCapacity
          clock := b.clock
          recvFits := b.recvFits
          sackFits := b.sackFits }
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
        f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }
  -- "Path discovery", then the SYN.
  obtain ⟨s2, hs2, ht2, m2⟩ := push_fx_mid W m1 .PathDiscovery (by omega)
  have r2 : TcbRel s2.tcb u := by rw [ht2]; exact r'
  have hsyn : (synEntry iss s.tcb.now).len.val = 0 := by simp [synEntry, send.Sent.EMPTY]
  obtain ⟨seg, hseg, hsegv⟩ := render_syn_spec W s2 r2
    (by cases passive <;> simp [u, TcpSpec.startSyn, scale]) hrel hsyn (by simp only [synEntry]; omega)
  obtain ⟨s3, hs3, -, m3⟩ := emit_mid W m2 seg (by simp; omega)
  refine ⟨s3, ?_, ?_⟩
  · unfold rules.Tcp.start_syn
    rw [h1, bind_ok, h2, bind_ok, hwn, bind_ok, hpb, bind_ok, hnx, bind_ok, hrg, bind_ok, hq1,
      bind_ok]
    rw [pushedT] at hq2
    simp only [synEntry] at hq2
    simp only [hq2, bind_ok]
    show (do
        let self1 ← rules.Tcp.push_fx W.asRef W.asMut W.clone W.services s1 rules.Fx.PathDiscovery
        let (segment, self2) ← rules.Tcp.render W.asRef W.asMut W.clone W.services self1
          (synEntry iss s.tcb.now)
        rules.Tcp.emit W.asRef W.asMut W.clone W.services self2 segment) = ok s3
    rw [hs2, bind_ok, hseg, bind_ok]
    exact hs3
  · have hfx : fx ++ (TcpSpec.startSyn t iss.val passive).2 =
        fx ++ [effect W.view rules.Fx.PathDiscovery] ++ [.segment (segment W.view seg)] := by
      rw [hsegv]
      simp [TcpSpec.startSyn, effect, u, sp]
    rw [hfx]
    exact m3

/-! ## OPEN with a remote socket (`active_open`) -/

/-- The relation in the middle of an event moves to services that still
draw from the world's source. -/
theorem services_mid {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) (st : S)
    (serves : W.Serves st) :
    Mid W { s with services := st } a t rel fx :=
  have o := mid.outlets
  have f := mid.frame
  have w := mid.body.window
  have bd := mid.body.board
  { mid with
    body :=
      { mid.body with
        tcb := { mid.body.tcb with }
        window := ⟨w.shape, w.runs, w.next, w.ready, w.held⟩
        board := ⟨bd.words, bd.span, bd.una, bd.marked, bd.clear, bd.count⟩
        send := by
          obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := mid.body.send
          exact ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩ }
    outlets := ⟨o.ip, o.user⟩
    frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, serves, f.recv,
      f.deferFits⟩ }

/-- An ISS in `[2^32, 2^33)` whose wire value is the source's at `now`. -/
theorem fresh_iss (src : TcpSpec.IssSource) (now : TcpSpec.Tick) (b : Bool) :
    ∃ iss, (TcpSpec.Event.activeOpen iss b).freshIss src now ∧
      (TcpSpec.Event.activeOpen iss b).IssInCycle := by
  refine ⟨2 ^ 32 + ((TcpSpec.wireSeq (src.at now)).toNat : Int), ?_, ?_⟩
  · simp only [TcpSpec.Event.freshIss]
    have h := (TcpSpec.wireSeq (src.at now)).toNat_lt
    apply UInt32.toNat.inj
    rw [TcpSpec.wireSeq_toNat]
    omega
  · have h := (TcpSpec.wireSeq (src.at now)).toNat_lt
    simp only [TcpSpec.Event.IssInCycle]
    omega

/-- RFC 9293 section 3.10.1, OPEN with a remote socket, and section
3.4.3's quiet time: the `.activeOpen` command core against the guarded
core. Blocked by quiet time it changes nothing; a broadcast remote is
refused; from CLOSED or LISTEN the world draws the ISS (section 3.4.1)
and `start_syn` sends the SYN; any other state answers "connection
already exists".

Beyond `Ready`, the core reads two invariants of the machine:
`Tcb.Opened` (no FIN taken in CLOSED or LISTEN, kept in `Tcb.Carried`) and
`up` (before the connection holds sequence space, a send urgent pointer
lies in the queued text). -/
theorem active_open_core (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] []) (ready : TcpSpec.Ready a.choice t)
    (opened : t.Opened)
    (up : TcpSpec.holdsSequence t.state = false → ∀ u, t.sndUp = some u →
      t.sndNext ≤ u ∧ u ≤ t.sndNext + (t.unsent.length : Int))
    (b : Bool) :
    let x : types.Command B := .ActiveOpen b
    ∃ iss, ((command W.view x).event iss).freshIss (W.source.forPair a.engine.pair) t.now ∧
      ((command W.view x).event iss).IssInCycle ∧
      ∃ s' fx, rules.Tcp.command_core W.asRef W.asMut W.clone W.services s x =
          ok ((TcpSpec.guardedCore t a.choice ((command W.view x).event iss)).2.2, s') ∧
        (TcpSpec.guardedCore t a.choice ((command W.view x).event iss)).2.1 =
          TcpSpec.guardedRelease t a.choice ((command W.view x).event iss) ++ fx ∧
        Mid W s' a (TcpSpec.guardedCore t a.choice ((command W.view x).event iss)).1
          (TcpSpec.guardedRelease t a.choice ((command W.view x).event iss)) fx := by
  intro x
  have r := mid.body.tcb
  have clock := mid.body.clock
  simp only [x, command, TcpSpec.Command.event, TcpSpec.guardedCore, TcpSpec.guardedRelease,
    TcpSpec.quietBlocked, rules.Tcp.command_core, rules.Tcp.active_open]
  rw [quiet_spec W s r clock, bind_ok]
  by_cases blocked : t.quietUntil.any (fun d => decide (t.now < d)) = true
  · obtain ⟨iss, hf, hc⟩ := fresh_iss (W.source.forPair a.engine.pair) t.now b
    refine ⟨iss, hf, hc, s, [], ?_, ?_, ?_⟩ <;> simp only [blocked, ↓reduceIte] <;> simp [mid]
  simp only [blocked, Bool.false_eq_true, ↓reduceIte, TcpSpec.stepCore, TcpSpec.releasedBy,
    List.nil_append]
  cases b
  · have hc := state_is (y := types.State.Closed) r.state
    have hl := state_is (y := types.State.Listen) r.state
    simp only [Bool.false_eq_true, ↓reduceIte, hc, hl, bind_ok]
    by_cases opening : t.state = .closed ∨ t.state = .listen
    · have hcl : (decide (t.state = state types.State.Closed) ||
          decide (t.state = state types.State.Listen)) = true := by
        rcases opening with h | h <;> simp [h, state]
      simp only [hcl, ↓reduceIte, opening]
      -- The world draws the ISS (RFC 9293 section 3.4.1).
      obtain ⟨rv, st', hiss, hseq, serves'⟩ := W.iss s.services s.tcb.now mid.frame.serves
      obtain ⟨cyc, hcyc⟩ : ∃ c, control.CYCLE = ok c ∧ c.val = 2 ^ 32 :=
        ⟨_, cycle_spec, rfl⟩
      have rvb := rv.hBounds
      simp only [UScalarTy.numBits] at rvb
      obtain ⟨iss, hissv, hissv'⟩ := TableProofs.ok_of_spec (U64.add_spec (x := cyc)
        (y := UScalar.cast .U64 rv) (by rw [hcyc.2, U32.cast_U64_val_eq]; scalar_tac))
      have issv : iss.val = 2 ^ 32 + rv.val := by
        rw [hissv', hcyc.2, U32.cast_U64_val_eq]
      have hdraw : rules.Tcp.draw_iss W.asRef W.asMut W.clone W.services s =
          ok (iss, { s with services := st' }) := by
        unfold rules.Tcp.draw_iss
        simp only [hiss, bind_ok, lift, hcyc.1]
        show (do
            let i3 ← cyc + UScalar.cast UScalarTy.U64 rv
            ok (i3, { s with services := st' })) = _
        rw [hissv]; simp only [bind_tc_ok]
      have m1 := services_mid mid st' serves'
      have holds : TcpSpec.holdsSequence t.state = false := by
        rcases opening with h | h <;> simp [h, TcpSpec.holdsSequence]
      obtain ⟨S0, Y, D, side⟩ := ready.side
      have room := side.room
      have cap := side.capacity
      have pos := ready.positions
      have phase := ready.wf.2.2.2.1 (by rcases opening with h | h <;> simp [h,
        TcpSpec.beforeEstablished])
      have noFin := opened.noFin (by rcases opening with h | h <;> simp [h, TcpSpec.finTaken])
      obtain ⟨s2, hs2, m2⟩ := start_syn_mid W m1 (by simp) iss (by omega) false holds noFin
        phase (side.idle holds) (by have := pos.sendCapacity; omega) (up holds) pos.scale
      refine ⟨(iss.val : Int), ?_, ?_, s2, (TcpSpec.startSyn t iss.val false).2, ?_, rfl, ?_⟩
      · simp only [TcpSpec.Event.freshIss, issv]
        rw [mid.frame.pair, ← r.now, ← hseq]
        apply UInt32.toNat.inj
        rw [TcpSpec.wireSeq_toNat]
        simp only [seq, UInt32.toNat_ofNat']
        omega
      · simp only [TcpSpec.Event.IssInCycle, issv]; omega
      · rw [hdraw, bind_ok]
        show (do
            let self2 ← rules.Tcp.start_syn W.asRef W.asMut W.clone W.services
              { s with services := st' } iss false
            ok (false, self2)) = _
        rw [hs2]; simp only [bind_tc_ok]
        rfl
      · simpa [TcpSpec.quiet] using m2
    · have hcl : (decide (t.state = state types.State.Closed) ||
          decide (t.state = state types.State.Listen)) = false := by
        simp only [state, Bool.or_eq_false_iff]
        exact ⟨decide_eq_false fun h => opening (Or.inl h), decide_eq_false fun h => opening (Or.inr h)⟩
      simp only [hcl, Bool.false_eq_true, ↓reduceIte, opening]
      obtain ⟨iss, hf, hc⟩ := fresh_iss (W.source.forPair a.engine.pair) t.now false
      obtain ⟨s', hs', -, m'⟩ := fail_mid W mid .Exists (by simp)
      exact ⟨iss, hf, hc, s', _, by simp only [hs', bind_ok], rfl, by simpa [error] using m'⟩
  · simp only [↓reduceIte]
    obtain ⟨iss, hf, hc⟩ := fresh_iss (W.source.forPair a.engine.pair) t.now true
    obtain ⟨s', hs', -, m'⟩ := fail_mid W mid .BadRemote (by simp)
    exact ⟨iss, hf, hc, s', _, by simp only [hs', bind_ok], rfl, by simpa [error] using m'⟩

/-! ## The contracts of `Contracts.lean`

`syn_mss_of`, `syn_scale_of`, `negotiate_of` and `take_syn_of` are the
contracts word for word. `start_syn_of_up` and `active_open_of_up` take one
more fact about every `Inside` TCB, `up`: before the connection holds
sequence space, a send urgent pointer lies in the queued text. Without it
both contracts are false (ledger 02:52); TS adds it to `Tcb.Carried`
(ledger 02:55, T0 03:07), and then `up` is `Inside`'s `carried` and both
contracts follow in one line each. Until then they are not counted. -/

/-- The fact `start_syn` and `active_open` need of every `Inside` TCB. -/
def UpInside : Prop :=
  ∀ (c : TcpSpec.Choice) (n : Nat) (t : TcpSpec.Tcb), Inside c n t →
    TcpSpec.holdsSequence t.state = false → ∀ u, t.sndUp = some u →
      t.sndNext ≤ u ∧ u ≤ t.sndNext + (t.unsent.length : Int)

theorem syn_mss_of (W : World B S) : SynMssContract W := fun p => syn_mss_spec W p

theorem syn_scale_of (W : World B S) : SynScaleContract W := fun p => syn_scale_spec W p

theorem negotiate_of (W : World B S) :
    NegotiateContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun _ _ _ _ _ p mid _ => negotiate_mid W mid p

theorem take_syn_of (W : World B S) :
    TakeSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p mid ins st clip
  have i := ins.1
  have noFin := i.carried.1.noFin (by rcases st with h | h <;> simp [h, TcpSpec.finTaken])
  have phase := i.wf.2.2.2.1 (by
    rcases st with h | h <;> simp [h, TcpSpec.beforeEstablished])
  exact take_syn_mid W mid p clip.2.2 noFin phase

/-- `start_syn_mid`'s premises from `Inside` in CLOSED or LISTEN. -/
theorem start_facts {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (ins : Inside c n t)
    (st : t.state = .closed ∨ t.state = .listen) :
    TcpSpec.holdsSequence t.state = false ∧ t.peerFin = false ∧ (t.ready = [] ∧ t.held = []) ∧
      t.outstanding = [] ∧ t.unsent.length < 2 ^ 40 ∧ t.receiveScale ≤ 14 := by
  obtain ⟨i, S0, Y, D, side⟩ := ins
  have holds : TcpSpec.holdsSequence t.state = false := by
    rcases st with h | h <;> simp [h, TcpSpec.holdsSequence]
  have room := side.room
  have cap := side.capacity
  have hc := i.capacity
  refine ⟨holds, i.carried.1.noFin (by rcases st with h | h <;> simp [h, TcpSpec.finTaken]),
    i.wf.2.2.2.1 (by rcases st with h | h <;> simp [h, TcpSpec.beforeEstablished]),
    side.idle holds, by omega, i.positions.scale⟩

theorem start_syn_of_up (W : World B S) (up : UpInside) :
    StartSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx iss passive mid ins st _ hi room
  obtain ⟨holds, noFin, phase, idle, small, scale⟩ := start_facts ins st
  exact start_syn_mid W mid (by simpa [TcpSpec.startSyn] using room) iss hi passive holds noFin
    phase idle small (up _ _ _ ins holds) scale

theorem active_open_of_up (W : World B S) (up : UpInside) :
    ActiveOpenContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t b mid ins
  have r := mid.body.tcb
  have clock := mid.body.clock
  simp only [TcpSpec.guardedCore, TcpSpec.quietBlocked, rules.Tcp.active_open]
  rw [quiet_spec W s r clock, bind_ok]
  by_cases blocked : t.quietUntil.any (fun d => decide (t.now < d)) = true
  · simp only [blocked, ↓reduceIte]
    exact ⟨s, rfl, mid⟩
  simp only [blocked, Bool.false_eq_true, ↓reduceIte, TcpSpec.stepCore]
  cases b
  · have hc := state_is (y := types.State.Closed) r.state
    have hl := state_is (y := types.State.Listen) r.state
    simp only [Bool.false_eq_true, ↓reduceIte, hc, hl, bind_ok]
    by_cases opening : t.state = .closed ∨ t.state = .listen
    · have hcl : (decide (t.state = state types.State.Closed) ||
          decide (t.state = state types.State.Listen)) = true := by
        rcases opening with h | h <;> simp [h, state]
      simp only [hcl, ↓reduceIte, opening]
      obtain ⟨rv, st', hiss, hseq, serves'⟩ := W.iss s.services s.tcb.now mid.frame.serves
      obtain ⟨cyc, hcyc⟩ : ∃ c, control.CYCLE = ok c ∧ c.val = 2 ^ 32 :=
        ⟨_, cycle_spec, rfl⟩
      have rvb := rv.hBounds
      simp only [UScalarTy.numBits] at rvb
      obtain ⟨iss, hissv, hissv'⟩ := TableProofs.ok_of_spec (U64.add_spec (x := cyc)
        (y := UScalar.cast .U64 rv) (by rw [hcyc.2, U32.cast_U64_val_eq]; scalar_tac))
      have issv : iss.val = 2 ^ 32 + rv.val := by
        rw [hissv', hcyc.2, U32.cast_U64_val_eq]
      have drawn : (iss.val : Int) = drawnIss W t := by
        have h := congrArg UInt32.toNat hseq
        rw [r.now] at h
        simp only [seq, UInt32.toNat_ofNat'] at h
        rw [drawnIss, issv, ← h]
        push_cast
        omega
      have hdraw : rules.Tcp.draw_iss W.asRef W.asMut W.clone W.services s =
          ok (iss, { s with services := st' }) := by
        unfold rules.Tcp.draw_iss
        simp only [hiss, bind_ok, lift, hcyc.1]
        show (do
            let i3 ← cyc + UScalar.cast UScalarTy.U64 rv
            ok (i3, { s with services := st' })) = _
        rw [hissv]; simp only [bind_tc_ok]
      have m1 := services_mid mid st' serves'
      obtain ⟨holds, noFin, phase, idle, small, scale⟩ := start_facts ins opening
      obtain ⟨s2, hs2, m2⟩ := start_syn_mid W m1 (by simp) iss (by omega) false holds noFin
        phase idle small (up _ _ _ ins holds) scale
      rw [← drawn]
      refine ⟨s2, ?_, by simpa [TcpSpec.quiet] using m2⟩
      rw [hdraw, bind_ok]
      show (do
          let self2 ← rules.Tcp.start_syn W.asRef W.asMut W.clone W.services
            { s with services := st' } iss false
          ok (false, self2)) = _
      rw [hs2]; simp only [bind_tc_ok]
      rfl
    · have hcl : (decide (t.state = state types.State.Closed) ||
          decide (t.state = state types.State.Listen)) = false := by
        simp only [state, Bool.or_eq_false_iff]
        exact ⟨decide_eq_false fun h => opening (Or.inl h),
          decide_eq_false fun h => opening (Or.inr h)⟩
      simp only [hcl, Bool.false_eq_true, ↓reduceIte, opening]
      obtain ⟨s', hs', -, m'⟩ := fail_mid W mid .Exists (by simp)
      exact ⟨s', by simp only [hs', bind_ok], by simpa [error] using m'⟩
  · simp only [↓reduceIte]
    obtain ⟨s', hs', -, m'⟩ := fail_mid W mid .BadRemote (by simp)
    exact ⟨s', by simp only [hs', bind_ok], by simpa [error] using m'⟩

#print axioms syn_mss_of
#print axioms syn_scale_of
#print axioms negotiate_of
#print axioms take_syn_of
#print axioms start_facts
#print axioms start_syn_of_up
#print axioms active_open_of_up
#print axioms services_mid
#print axioms fresh_iss
#print axioms active_open_core
#print axioms start_syn_mid
#print axioms largest_window_spec
#print axioms syn_tcb_spec
#print axioms cap14
#print axioms negotiate_mid
#print axioms octets_clone_spec
#print axioms segment_clone_spec
#print axioms take_syn_mid
#print axioms has_ece
#print axioms syn_mss_spec
#print axioms syn_scale_spec
#print axioms segment_sackPermitted
#print axioms shift_window

end TcpEngineRefines
