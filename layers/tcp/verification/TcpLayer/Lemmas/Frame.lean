import TcpLayer.Lemmas.Frame.Reads
/-! # The frame theorem for `RowMatchesInc` (`TcpLayerTopFrame`)

## Each field across a log step

`Fld.log_frame`: a field holds for the same row against the record's log
after a step (`inc.appendOwn sfx`, call log `l'`) when it held before and
the step keeps every group of log observers the field reads
(`Fld.logReads`). Proved once per field.

Two fields need more than their own statement: `retrans_sync` reads the
retransmission observers at SND.UNA only while SND.UNA is outstanding, which
follows from `snd_sync` of the same match and the row's send bounds
(`RowBounds`, a conjunct of `RowsInv.slot_wf` for every row with a four-tuple:
`rowBounds_of_rowsInv`);
`rcv_sync` reads the ACKs sent against RCV.NXT, which its own receive-state
conjunct ties to the row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- The send bounds of a live row (`RowsInv.slot_wf`): ISS ≤ SND.UNA ≤ SND.MAX
and at most 2^30 + 2 octets in flight. -/
def RowBounds {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val - row.send.una.val ≤ 1073741826

/-- A live row in a slot of a host meeting `RowsInv` has its send bounds. -/
theorem rowBounds_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hs : SlotSome mem s i row) : HasFourTuple row.state → RowBounds row := by
  intro hft
  have h2 := ((hrows.slot_wf i row hs).connected hft).iss_le_una
  have h3 := ((hrows.slot_wf i row hs).connected hft).una_le_next
  have h4 := ((hrows.slot_wf i row hs).connected hft).next_le_max
  have h6 := ((hrows.slot_wf i row hs).connected hft).send_room
  exact ⟨h2, le_trans h3 h4, span_of_room h6⟩

/-- SND.UNA is outstanding while SND.UNA < SND.MAX, within the window. -/
theorem outstanding_una_of (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, ← TcpProtoSpec.SerialEquivalence.inRange32_eq, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    have hm : (UInt32.ofNat m).toNat = m % 4294967296 := by simp
    have hu : (UInt32.ofNat u).toNat = u % 4294967296 := by simp
    rw [UInt32.toNat_sub, hm, hu]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  change decide ((UInt32.ofNat u - UInt32.ofNat u).toNat < (UInt32.ofNat m - UInt32.ofNat u).toNat) = true
  rw [hzero, hsub]; simp [hlt]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The fields whose log reads go only through their groups of log observers:
all but `retrans_sync` (it also reads the row's send bounds) and `agreed_sync`
(it reads the Agreed itself). -/
def Fld.swapFrames : Fld → Bool
  | .retrans_sync | .agreed_sync | .syn_ack_ts_offer | .unacked_rx_le => false
  | _ => true

/-- A field of `swapFrames` holds for the same row against any log `inc'` of the
same record start and pair (the Agreed may change) when the step keeps every
group of log observers it reads. -/
theorem Fld.log_frame_to (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hf : f.swapFrames = true) (hstart : inc'.start = inc.start) (hpair : inc'.pair = inc.pair)
    (hk : ∀ o ∈ f.logReads, o.KeptTo nm l inc l' inc')
    (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l' nm row inc' := by
  cases f
  case in_names => exact (hk .names (by decide)) nm h
  case not_ended =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.1 h
  case not_awaiting_rst =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.2.1 h
  case not_pending_abort =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.2.2.1 h
  case no_abort_call =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.2.2.2.1 h
  case no_pending_obl =>
    have k := hk .obl (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k h
  case stream_closed =>
    have k := hk .closures (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k h
  case early_last_newest =>
    have k := hk .newest (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact fun hft hlen y hy hle => h hft hlen y (k y hy) hle
  case probe_at_sync =>
    have k := hk .probeLatch (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    dsimp only [Fld.holds, ProbeAtSync] at h ⊢
    intro hft hntw
    rcases h hft hntw with h0 | ⟨h1, h2, h3⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2, fun he => ⟨(h3 he).1, k (h3 he).2⟩⟩
  case live_sync =>
    have k := hk .live (by decide)
    have kc := hk .calls (by decide)
    simp only [Obs.KeptTo, keptOf] at k kc
    dsimp only [Fld.holds] at h ⊢
    intro hft
    obtain ⟨h1, h2⟩ := h hft
    exact ⟨k.2.2.2.2 h1, fun hss => by rw [kc.2.1]; exact h2 hss⟩
  case path_room =>
    have k := hk .pathRoom (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k h
  case ack_owed_read =>
    have ka := hk .ackAllowance (by decide)
    have ko := hk .owed (by decide)
    have ks := hk .ackSince (by decide)
    simp only [Obs.KeptTo, keptOf] at ka ko ks
    dsimp only [Fld.holds] at h ⊢
    intro hft hss hao h0 hno
    rw [ka] at h0
    rw [ko] at hno
    exact ks (h hft hss hao h0 hno)
  case listen_sync =>
    have k := hk .listenLog (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact fun hst => k (boundToAddr row.bound) (UInt16.ofNat row.ends.local_port.val) (h hst)
  case ts_sync =>
    have kt := hk .ts (by decide)
    have kb := hk .bytesSent (by decide)
    simp only [Obs.KeptTo, keptOf] at kt kb
    dsimp only [Fld.holds] at h ⊢
    intro hft hs
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h hft hs
    refine ⟨fun hss => kt.1 (p1 hss), p2, p3, fun t => by simpa only [kb] using p4 t,
      by simpa only [kb] using p5, fun t ht => by simpa only [kb] using p6 t ht,
      fun tc' htc' => ?_⟩
    obtain ⟨tc, htc, e1, e2, e3, e4⟩ := kt.2 tc' htc'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
    exact ⟨e1.trans q1, e2.trans q2, e3.trans q3, fun hv => q4 (by rw [← e4]; exact hv), q5, q6⟩
  case cong_sync => exact (hk .congF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case cubic_sync =>
    have ks := hk .syns (by decide)
    have kc := hk .cubicCa (by decide)
    simp only [Obs.KeptTo, keptOf] at ks kc
    intro hft hntw hep
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h hft hntw hep
    exact ⟨ks.2.2.2.2.2.2.trans e1, e2, e3, e4, le_trans e5 (max_le_max kc le_rfl), e6, e7⟩
  case ecn_sync => exact (hk .ecnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case karn_sync => exact (hk .karnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case rcv_sync =>
    have kr := hk .rcv (by decide)
    have ks := hk .sentAcks (by decide)
    simp only [Obs.KeptTo, keptOf] at kr ks
    dsimp only [Fld.holds] at h ⊢
    intro hft hss
    obtain ⟨rs, hrs, hn, hfd, hfn, hpf, hs1, hs2, hq⟩ := h hft hss
    have hok : SentAcksOk inc.agreed inc.proto row.recv.next.val row.recv.edge.val := by
      unfold SentAcksOk; exact ⟨hs1, hs2⟩
    have hok' := ks.2 row.recv.next.val row.recv.edge.val
      ⟨rs, hrs, hn⟩ hok
    unfold SentAcksOk at hok'
    obtain ⟨t1, t2⟩ := hok'
    exact ⟨rs, by rw [kr.1]; exact hrs, hn, hfd, hfn, by rw [kr.2.1]; exact hpf, t1, t2, hq⟩
  case retrans_sync => exact absurd hf (by decide)
  case agreed_sync => exact absurd hf (by decide)
  case syn_ack_ts_offer => exact absurd hf (by decide)
  case unacked_rx_le => exact absurd hf (by decide)
  all_goals
    simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Obs.KeptTo, keptOf, List.not_mem_nil, IsEmpty.forall_iff, implies_true] at hk
    first
      | simpa only [Fld.holds, hpair, hk] using h
      | simpa only [Fld.holds, hstart, hk] using h

/-- A field holds for the same row after a log step that keeps every group of
log observers it reads. -/
theorem Fld.log_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (hk : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx)
    (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l' nm row (Inc.appendOwn inc sfx) := by
  cases hs : f.swapFrames
  case true =>
    exact f.log_frame_to (l := l) (inc := inc) (inc' := Inc.appendOwn inc sfx) hs rfl rfl
      (fun o ho => hk o ho) h
  case false =>
    cases f
    case retrans_sync =>
      have kst := hk .stall (by decide)
      have kp := hk .pfx (by decide)
      have kc := hk .calls (by decide)
      simp only [Obs.Kept, keptOf] at kst kp kc
      have hsnd := hm.snd_sync
      dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
      intro hft hlt
      obtain ⟨hb1, -, hb3⟩ := hb hft
      obtain ⟨si, su, sn, -⟩ := hsnd hft (by omega)
      have hout : outstanding (sndState inc.agreed (proj (entries inc.log)))
          (UInt32.ofNat row.send.una.val) = true :=
        outstanding_una_of _ _ _ (by rw [show proj (entries inc.log) = inc.proto from rfl, si]; rfl)
          su sn hlt hb3
      obtain ⟨e1, e2, e3⟩ := kst.2 _ hout
      obtain ⟨s, hs⟩ := kp
      obtain ⟨r1, r2, r3, r4⟩ := h hft hlt
      refine ⟨by rw [e1]; exact r1, r2, fun hw => by rw [e2]; exact r3 hw, fun hrad hrep => ?_⟩
      rw [kc.2.2.2.2.2.2.2.2.1] at hrep
      obtain ⟨k, t, hsame, hreach, hkt⟩ := r4 hrad hrep
      have hkl : k < (entries inc.log).length := hsame.elim (·.1) (·.1)
      refine ⟨k, t, e3 k hsame, ?_, ?_⟩
      · rw [hs, List.take_append_of_le_length (Nat.le_of_lt hkl)]; exact hreach
      · rw [hs, List.getElem?_append_left hkl]; exact hkt
    case agreed_sync =>
      simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, Obs.Kept, keptOf] at hk
      simpa only [Fld.holds, appendOwn_agreed, hk] using h
    case syn_ack_ts_offer =>
      have ks := hk .syns (by decide)
      simp only [Obs.Kept, keptOf] at ks
      obtain ⟨e1, e2, -⟩ := ks
      dsimp only [Fld.holds] at h ⊢
      intro hft hu hns hsyn syn hpi
      rw [appendOwn_start, appendOwn_agreed]
      rw [e1] at hsyn
      rw [peerInitialSyn_of_peerSyns_eq e2] at hpi
      obtain ⟨pre, e, hf, hv⟩ := h hft hu hns hsyn syn hpi
      exact ⟨pre, e, by rw [appendOwn_entries]; exact synTaken_find_append hf, hv⟩
    case unacked_rx_le =>
      have kr := hk .rxProc (by decide)
      simp only [Obs.Kept, keptOf] at kr
      obtain ⟨e1, -⟩ := kr
      dsimp only [Fld.holds] at h ⊢
      exact unackedRxLe_quiet h id id (fun _ => ⟨appendOwn_agreed inc sfx, Nat.le_refl _, Nat.le_refl _⟩)
        (proj (entries sfx)) (appendOwn_proto inc sfx)
        (unacked_quiet_of_rxProc (appendOwn_proto inc sfx) e1)
    all_goals exact absurd hs (by decide)

end

end TcpLayerTopFrame


/-! ## Keeping a group of log observers composes

`Obs.KeptTo.trans`: keeping a group composes over consecutive steps, each to a
log of its own; `Obs.Kept.trans` is its case for appended events.
A step that keeps group `o` from `l1`, `inc` to `l2`,
`inc.appendOwn s1`, followed by one that keeps it from there to `l3` and
`(inc.appendOwn s1).appendOwn s2`, keeps it from `l1`, `inc` to `l3`,
`inc.appendOwn (s1 ++ s2)`. So the events of a step are taken one at a time:
each event class proves which groups one event keeps, and a step of several
events keeps a group when each of its events does.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- Keeping a group composes over consecutive steps, each to a log of its own. -/
theorem Obs.KeptTo.trans (o : Obs) {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)}
    {inc1 inc2 inc3 : Inc Msg}
    (h1 : o.KeptTo nm l1 inc1 l2 inc2) (h2 : o.KeptTo nm l2 inc2 l3 inc3) :
    o.KeptTo nm l1 inc1 l3 inc3 := by
  cases o <;> simp only [Obs.KeptTo, keptOf] at h1 h2 ⊢
  case names => exact fun n hn => h2 n (h1 n hn)
  case live =>
    exact ⟨fun x => h2.1 (h1.1 x), fun x => h2.2.1 (h1.2.1 x), fun x => h2.2.2.1 (h1.2.2.1 x),
      fun x => h2.2.2.2.1 (h1.2.2.2.1 x), fun x => h2.2.2.2.2 (h1.2.2.2.2 x)⟩
  case obl => exact fun x => h2 (h1 x)
  case pathRoom => exact fun x => h2 (h1 x)
  case ackSince => exact fun x => h2 (h1 x)
  case listenLog => exact fun b port x => h2 b port (h1 b port x)
  case congF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case ecnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case pfx =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
  case sentAcks =>
    refine ⟨h2.1.trans h1.1, fun n e hn hok => h2.2 n e ?_ (h1.2 n e hn hok)⟩
    obtain ⟨rs, hrs, hnx⟩ := hn
    exact ⟨rs, by rw [h1.1]; exact hrs, hnx⟩
  case ts =>
    refine ⟨fun x => h2.1 (h1.1 x), fun tc2 htc2 => ?_⟩
    obtain ⟨tc1, htc1, a1, a2, a3, a4⟩ := h2.2 tc2 htc2
    obtain ⟨tc, htc, b1, b2, b3, b4⟩ := h1.2 tc1 htc1
    exact ⟨tc, htc, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  case stall =>
    refine ⟨h2.1.trans h1.1, fun y hy => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h1.2 y hy
    obtain ⟨b1, b2, b3⟩ := h2.2 y (by rw [h1.1]; exact hy)
    exact ⟨b1.trans a1, b2.trans a2, fun k hk => b3 k (a3 k hk)⟩
  case cubicCa => exact h1.trans h2
  case closures => exact fun x => h2 (h1 x)
  case probeLatch => exact fun x => h2 (h1 x)
  case newest => exact fun y x => h1 y (h2 y x)
  all_goals first
    | exact h2.trans h1
    | simp only [h2, h1, and_self, implies_true]

/-- Keeping a group composes over consecutive events. -/
theorem Obs.Kept.trans (o : Obs) {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)} {inc : Inc Msg}
    {s1 s2 : List (Ev Msg)}
    (h1 : o.Kept nm l1 inc l2 s1) (h2 : o.Kept nm l2 (Inc.appendOwn inc s1) l3 s2) :
    o.Kept nm l1 inc l3 (s1 ++ s2) := by
  have h := Obs.KeptTo.trans o (nm := nm) (l1 := l1) (l2 := l2) (l3 := l3) (inc1 := inc)
    (inc2 := Inc.appendOwn inc s1)
    (inc3 := Inc.appendOwn (Inc.appendOwn inc s1) s2) h1 h2
  rw [appendOwn_appendOwn] at h
  exact h

/-- Keeping a list of groups composes over consecutive events. -/
theorem Obs.kept_trans_all {kept : List Obs} {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)}
    {inc : Inc Msg} {s1 s2 : List (Ev Msg)}
    (h1 : ∀ o ∈ kept, o.Kept nm l1 inc l2 s1)
    (h2 : ∀ o ∈ kept, o.Kept nm l2 (Inc.appendOwn inc s1) l3 s2) :
    ∀ o ∈ kept, o.Kept nm l1 inc l3 (s1 ++ s2) :=
  fun o ho => Obs.Kept.trans o (h1 o ho) (h2 o ho)


/-- Events that send no ACK-bearing segment without SYN or RST keep `ackSince`. -/
theorem Obs.ackSince_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (h : ∀ e ∈ entries sfx, AckSend e = false) :
    Obs.ackSince.Kept nm l inc l' sfx := by
  simp only [Obs.Kept, keptOf]
  intro hr
  rw [appendOwn_entries]
  exact readSinceAck_append h hr

end TcpLayerTopFrame


/-! ## The frame theorem

A step takes a row `row` matched against its record's last log `inc` and the
call log `l` to a row `row'`, the log `inc.appendOwn sfx` (its own events
with `sfx` appended) and a call log `l'`. It states:

* `changed`: the row parts it may change; every other part is kept
  (`Part.Same`: equal, or for `now` grown);
* `kept`: the groups of log observers its events keep (`Obs.Kept`).

`rowMatchesInc_frame` then gives the new match from the old one, the row's
send bounds, and a proof of only the touched fields: those that read a
changed part or a group not in `kept` (`Fld.Touched`). Every other field is
carried by `Fld.row_frame` and `Fld.log_frame`, each proved once per field.

Use: `refine rowMatchesInc_frame hm hb [parts] hparts [groups] hgroups ?_`,
then `frame_rest`, which leaves one goal per touched field, named by the
field (`case owed_sync => ...`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

/-- Field `f` reads a part in `changed` or a group of log observers not in `kept`. -/
def Fld.Touched (f : Fld) (changed : List Part) (kept : List Obs) : Bool :=
  f.rowReads.any (fun p => decide (p ∈ changed)) || f.logReads.any (fun o => decide (o ∉ kept))

theorem Fld.untouched_row {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ p ∈ f.rowReads, p ∉ changed := by
  intro p hp hc
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.1 p hp hc

theorem Fld.untouched_log {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ o ∈ f.logReads, o ∈ kept := by
  intro o ho
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact Classical.byContradiction fun hn => h.2 o ho hn

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The frame theorem: a step that changes only the row parts in `changed`
and keeps the groups of log observers in `kept` keeps every field of the
match that reads neither; the step proves the touched fields. -/
theorem rowMatchesInc_frame {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.Touched changed kept = true →
      f.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.Touched changed kept with
  | true => exact hrest f ht
  | false =>
    have hlog' : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log ht o ho)
    have hrow' : RowAgree f.rowReads row row' :=
      fun p hp => hrow p (Fld.untouched_row ht p hp)
    exact f.row_frame hrow' (f.log_frame hm hb hlog' (rowMatchesInc_field hm f))

/-- The frame theorem for a log extended in place by one event of its own:
`{ inc with own := inc.own ++ [e] }` (`TcpLayerTopRecoverable.extendLast inc e`), the log
`Inc.appendOwn inc [e]`. The step proves the touched fields against `Inc.appendOwn inc [e]`. -/
theorem rowMatchesInc_frame_extendLast {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {e : Ev Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' [e])
    (hrest : ∀ f : Fld, f.Touched changed kept = true →
      f.holds lwB lwE l' nm row' (Inc.appendOwn inc [e])) :
    RowMatchesInc lwB lwE l' nm row' { inc with own := inc.own ++ [e] } :=
  rowMatchesInc_frame hm hb changed hrow kept hlog hrest

/-- `ack_owed_read` on a log whose last protocol event is an arrival: the arrival leaves ACK
credit (RFC 5681 section 4.2). -/
theorem ackOwedRead_of_received {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {p : List Event} {x : Rx} (hp : inc.proto = p ++ [.received x]) :
    Fld.ack_owed_read.holds lwB lwE l nm row inc := by
  intro _ _ _ h0 _
  rw [hp] at h0
  have := ackAllowance_snoc_received_pos inc.agreed p x
  omega

/-- `ack_owed_read` across a step that keeps the row's state and owed ACK, the ACK credit
and the owed replies, and appends no ACK-bearing segment sent without SYN or RST. -/
theorem ackOwedRead_of_kept {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (hst : row'.state = row.state) (hao : row'.ack_owed = row.ack_owed)
    (hka : Obs.ackAllowance.Kept nm l inc l' sfx) (hko : Obs.owed.Kept nm l inc l' sfx)
    (hes : ∀ e ∈ entries sfx, AckSend e = false) :
    Fld.ack_owed_read.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine Fld.ack_owed_read.row_frame (row := row) (fun p hp => ?_)
    (Fld.ack_owed_read.log_frame hm hb (fun o ho => ?_) (rowMatchesInc_field hm _))
  · simp only [Fld.rowReads, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hst
    · exact hao
  · simp only [Fld.logReads, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact hka
    · exact hko
    · simp only [Obs.Kept, keptOf]
      intro hr
      rw [appendOwn_entries]
      exact readSinceAck_append hes hr

/-- The row-only frame: a step that changes only the parts in `changed` and
leaves the logs as they were keeps every field that reads no changed part. -/
theorem rowMatchesInc_row_step {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hrest : ∀ f : Fld, f.rowReads.any (fun p => decide (p ∈ changed)) = true →
      f.holds lwB lwE l nm row' inc) :
    RowMatchesInc lwB lwE l nm row' inc := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.rowReads.any (fun p => decide (p ∈ changed)) with
  | true => exact hrest f ht
  | false =>
    have hrow' : RowAgree f.rowReads row row' := fun p hp => hrow p (by
      intro hc
      simp only [List.any_eq_false, decide_eq_true_eq] at ht
      exact ht p hp hc)
    exact f.row_frame hrow' (rowMatchesInc_field hm f)

end

/-- After `refine rowMatchesInc_frame ... ?_` (or `rowMatchesInc_row_step`):
one goal per touched field, the untouched ones closed by evaluation. -/
macro "frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf))

end TcpLayerTopFrame


/-! ## A frame for steps that change the row's state and the Agreed

`rowMatchesInc_frame` carries the fields of
`RowMatchesInc` a step does not touch, for a step that keeps the record's
Agreed (`Inc.appendOwn`) and, through `Part.state`, keeps the row's state for
almost every field. A SYN-SENT SYN,ACK changes both: the state becomes
ESTABLISHED and the Agreed is swapped. This section widens the frame:

* `Fld.offIn f s`: field `f` says nothing while the row is in state `s`
  (every clause is guarded by another state). `Fld.off_holds`.
* `Fld.offAcked f`: field `f` says nothing once our SYN is acknowledged
  (ISS < SND.UNA <= SND.MAX). `Fld.offAcked_holds`.
* `Fld.stateBlind f` and `StateNeutral s`: `f` reads the state only through
  `HasFourTuple` and the TIME-WAIT, CLOSING, LAST-ACK, FIN-WAIT-2 and LISTEN
  tests, which agree on SYN-SENT, ESTABLISHED and CLOSE-WAIT.
  `Fld.state_frame` carries `f` across a state change inside `StateNeutral`
  that does not enter SYN-SENT from another state (`NotIntoSynSent`, for the
  guard of `ecn_sync`'s marker clause).
* `CrossingStates s s'`: SYN-SENT -> SYN-RECEIVED (a crossing `<SYN>`), across
  which the same tests agree. `Fld.state_frame_crossing`.
* `rowMatchesInc_step`: the generic producer. The log side is any log `inc'`
  of the same record start and pair (the Agreed may change): the step names
  the groups of log observers its events keep (`Obs.KeptTo`, from the kind of
  event), and any further fields whose log reads it keeps (`FieldKept`), and
  proves the fields `Fld.Needs` leaves, one goal per field (`step_rest`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- Every field, once. -/
def Fld.all : List Fld :=
  [.in_names, .not_ended, .not_awaiting_rst, .not_pending_abort, .no_abort_call, .no_owed_rst,
    .no_pending_obl, .sent_le_now, .pair_eq, .phase_eq, .listening_eq, .listen_sync,
    .syn_sent_syns, .syn_recv_passive, .syn_recv_reopened, .syn_recv_not_resumed,
    .syn_recv_listen_carried, .agreed_scaling_sync, .agreed_sack_sync,
    .repair_sack_sync, .live_sync, .state_sync,
    .fin_called_iff,
    .fin_in_closing, .fin_sent_iff, .snd_sync, .unsent_syn_no_syns, .rcv_sync,
    .rx_ack_window_sync, .rx_urgent_sync, .agreed_sync, .our_syns_ws, .ts_sync, .settings_sync,
    .cong_sync, .cubic_sync, .ecn_sync, .owed_sync, .receive_mss_ok, .path_room, .syn_unacked_no_text,
    .syn_ack_peer_sync, .ecn_setup_syn_ack, .urgent_sync, .alive_sync, .ack_allowance_sync, .ack_owed_read,
    .ack_timer_unacked, .syn_probe_unanswered, .tw_una_max, .tw_retransmit_clear,
    .settings_reads, .retrans_sync, .probe_at_sync, .rto_sync, .retrans_timer_ge_lastSend, .last_send_rto,
    .karn_sync, .sent_before, .written_eq, .send_buf_bytes, .recv_buf_bytes, .recv_early_bytes,
    .early_above_next, .kept_fin_backed, .rx_urgent_floor, .crossing_offers,
    .syn_recv_crossing_offer, .syn_unacked_fin_sent, .early_fin_below_edge,
    .syn_unacked_syn_acks, .syn_ack_ts_stamps, .syn_sent_edge, .syn_ack_ts_offer, .unacked_rx_le, .stream_closed,
    .early_last_newest]

theorem Fld.mem_all (f : Fld) : f ∈ Fld.all := by
  cases f <;> simp [Fld.all]

/-- Field `f` says nothing while the row is in state `s`. -/
def Fld.offIn : Fld → conn.State → Bool
  | .listen_sync, s => match s with | .Listen => false | _ => true
  | .syn_sent_syns, s | .syn_sent_edge, s => match s with | .SynSent => false | _ => true
  | .syn_recv_passive, s | .syn_recv_reopened, s | .syn_recv_not_resumed, s
  | .syn_recv_listen_carried, s | .syn_recv_crossing_offer, s =>
    match s with | .SynReceived => false | _ => true
  | .fin_in_closing, s => match s with
    | .FinWait1 | .FinWait2 | .Closing | .LastAck | .TimeWait => false
    | _ => true
  | .syn_unacked_no_text, s => match s with | .FinWait1 => false | _ => true
  | .syn_unacked_fin_sent, s => match s with | .FinWait1 | .Closing => false | _ => true
  | .syn_ack_ts_stamps, s => match s with | .Closed | .Listen => true | _ => false
  | .syn_ack_peer_sync, s => match s with | .SynReceived | .FinWait1 => false | _ => true
  | .tw_una_max, s | .tw_retransmit_clear, s => match s with | .TimeWait => false | _ => true
  | .cubic_sync, s => match s with | .Closed | .Listen | .TimeWait => true | _ => false
  | .probe_at_sync, s => match s with | .Closed | .TimeWait => true | _ => false
  | _, _ => false

/-- Field `f` says nothing once our SYN is acknowledged. -/
def Fld.offAcked : Fld → Bool
  | .unsent_syn_no_syns | .syn_unacked_no_text | .syn_unacked_fin_sent | .syn_ack_peer_sync | .ecn_setup_syn_ack
  | .syn_probe_unanswered | .syn_unacked_syn_acks | .syn_ack_ts_offer => true
  | _ => false

/-- The states in which every state test of a `stateBlind` field agrees. -/
def StateNeutral : conn.State → Bool
  | .SynSent | .Established | .CloseWait => true
  | _ => false

/-- Field `f` reads the row's state only through `HasFourTuple`, `≠ TIME-WAIT`
and the LISTEN, TIME-WAIT, CLOSING, LAST-ACK and FIN-WAIT-2 tests. -/
def Fld.stateBlind : Fld → Bool
  | .pair_eq | .listening_eq | .state_sync | .fin_called_iff | .fin_sent_iff | .snd_sync
  | .unsent_syn_no_syns | .rx_ack_window_sync | .cong_sync | .cubic_sync | .ecn_sync
  | .owed_sync | .repair_sack_sync
  | .receive_mss_ok | .urgent_sync | .alive_sync | .retrans_sync | .probe_at_sync | .rto_sync
  | .retrans_timer_ge_lastSend | .last_send_rto | .karn_sync | .sent_before | .written_eq
  | .send_buf_bytes | .early_above_next | .kept_fin_backed | .ecn_setup_syn_ack
  | .syn_probe_unanswered | .early_last_newest => true
  | _ => false

theorem hasFourTuple_eq_of_neutral {s s' : conn.State} (hn : StateNeutral s = true)
    (hn' : StateNeutral s' = true) : HasFourTuple s' = HasFourTuple s := by
  cases s <;> cases s' <;> simp_all [StateNeutral, HasFourTuple]

theorem timeWait_eq_of_neutral {s s' : conn.State} (hn : StateNeutral s = true)
    (hn' : StateNeutral s' = true) : (s' = .TimeWait) = (s = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [StateNeutral]

/-- The change from `s` to `s'` does not enter SYN-SENT from another state. The
guard of `RowMatchesInc.ecn_sync`'s marker clause (`MarkerCovers`) reads
SYN-SENT; no step enters SYN-SENT from ESTABLISHED or CLOSE-WAIT. -/
def NotIntoSynSent : conn.State → conn.State → Bool
  | .SynSent, _ => true
  | _, .SynSent => false
  | _, _ => true

theorem synSent_of_notIntoSynSent {s s' : conn.State} (h : NotIntoSynSent s s' = true)
    (h' : s' = .SynSent) : s = .SynSent := by
  subst h'
  cases s <;> first | rfl | (simp [NotIntoSynSent] at h)

/-- The state changes outside `StateNeutral` across which every state test of a
`stateBlind` field agrees: SYN-SENT -> SYN-RECEIVED (a crossing `<SYN>`, RFC 9293
section 3.10.7.3). Both have a 4-tuple and fail the LISTEN, TIME-WAIT, CLOSING,
LAST-ACK and FIN-WAIT-2 tests. -/
def CrossingStates : conn.State → conn.State → Bool
  | .SynSent, .SynReceived => true
  | _, _ => false

theorem hasFourTuple_eq_of_crossing {s s' : conn.State} (hc : CrossingStates s s' = true) :
    HasFourTuple s' = HasFourTuple s := by
  cases s <;> cases s' <;> simp_all [CrossingStates, HasFourTuple]

theorem timeWait_eq_of_crossing {s s' : conn.State} (hc : CrossingStates s s' = true) :
    (s' = .TimeWait) = (s = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [CrossingStates]

theorem synSent_of_crossing {s s' : conn.State} (hc : CrossingStates s s' = true) :
    s = .SynSent := by
  cases s <;> cases s' <;> first | rfl | (simp [CrossingStates] at hc)

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A field that says nothing in the row's state holds. -/
theorem Fld.off_holds (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : f.offIn row.state = true) : f.holds lwB lwE l nm row inc := by
  cases f
  case cubic_sync =>
    cases state : row.state <;> rw [state] at h <;> simp [Fld.offIn] at h <;>
      simp [Fld.holds, rowCubicSync, state, HasFourTuple]
  case syn_ack_ts_stamps =>
    dsimp only [Fld.holds]
    intro hft
    cases hs : row.state <;> rw [hs] at h hft <;> simp [Fld.offIn] at h <;> simp [HasFourTuple] at hft
  case probe_at_sync =>
    dsimp only [Fld.holds, ProbeAtSync]
    intro hft hntw
    cases hs : row.state <;> rw [hs] at h hft hntw <;> simp [Fld.offIn] at h <;>
      simp [HasFourTuple] at hft hntw
  all_goals first
    | exact absurd h Bool.false_ne_true
    | (dsimp only [Fld.holds]
       cases hs : row.state <;> rw [hs] at h <;> simp [Fld.offIn] at h <;> simp [hs])

/-- A field that says nothing once our SYN is acknowledged holds. -/
theorem Fld.offAcked_holds (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : f.offAcked = true)
    (hack : row.send.iss.val < row.send.una.val ∧ row.send.una.val ≤ row.send.max.val) :
    f.holds lwB lwE l nm row inc := by
  have hne : row.send.una ≠ row.send.iss := fun e => by
    have := congrArg UScalar.val e; omega
  cases f
  all_goals try exact absurd h Bool.false_ne_true
  case unsent_syn_no_syns => intro _ hmx; omega
  case syn_unacked_no_text => intro _ he; exact absurd he hne
  case syn_unacked_fin_sent => intro _ he; exact absurd he hne
  case syn_unacked_syn_acks => intro _ he; exact absurd he hne
  case syn_ack_ts_offer => intro _ he; exact absurd he hne
  case syn_ack_peer_sync => intro _ _ he; exact absurd he hne
  case ecn_setup_syn_ack => intro _ _ he; exact absurd he hne
  case syn_probe_unanswered => intro _ he; exact absurd he hne

/-- The match of a row in one of the states `sts`, from a proof of only the fields not vacuous
in every state of `sts`: for a step that starts a new incarnation (a SYN taken in LISTEN or in
TIME-WAIT), where the old match carries nothing over. -/
theorem rowMatchesInc_of_states {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (sts : List conn.State) (hst : row.state ∈ sts)
    (h : ∀ f : Fld, sts.all f.offIn = false → f.holds lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm row inc := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases hoff : sts.all f.offIn with
  | true => exact f.off_holds (List.all_eq_true.mp hoff _ hst)
  | false => exact h f hoff

section ProbeAt
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A move between states with a four-tuple and the same TIME-WAIT test keeps the field. -/
theorem probeAt_stateMove {row row' : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (hft : HasFourTuple row'.state = HasFourTuple row.state)
    (htw : (row'.state = .TimeWait) = (row.state = .TimeWait)) (hl : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived)
    (hs : ∀ p ∈ Fld.probe_at_sync.rowReads, p ≠ .state → p.Same row row')
    (h : ProbeAtSync row a q) :
    ProbeAtSync row' a q := by
  unfold ProbeAtSync at *
  have e2 : row'.send.una = row.send.una := hs .sendUna (by decide) (by decide)
  have e3 : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
  have e4 : row'.retrans.probe_at = row.retrans.probe_at := hs .probeAt (by decide) (by decide)
  intro hft' hntw'
  have hf : HasFourTuple row.state := by rw [← hft]; exact hft'.resolve_right hl
  have hn : row.state ≠ .TimeWait := fun h0 => hntw' (htw ▸ h0)
  rw [e2, e3, e4]
  rcases h (Or.inl hf) hn with h0 | ⟨⟨-, s1, s2⟩, h1, h2⟩
  · exact Or.inl h0
  · refine Or.inr ⟨⟨hft'.resolve_right hl, fun e => ?_, fun e => ?_⟩, h1, h2⟩
    · rcases hpre (Or.inl e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · rcases hpre (Or.inr e) with e' | e'
      · exact s1 e'
      · exact s2 e'

end ProbeAt

/-- A state-blind field holds after a change of state inside `StateNeutral`, not
into SYN-SENT from another state, that keeps every other part it reads. -/
theorem Fld.state_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hn : StateNeutral row.state = true) (hn' : StateNeutral row'.state = true)
    (hns : NotIntoSynSent row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  have hft := hasFourTuple_eq_of_neutral hn hn'
  have htw := timeWait_eq_of_neutral hn hn'
  cases f
  all_goals try exact absurd hb Bool.false_ne_true
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by intro h0; rw [h0] at hn'; simp [StateNeutral] at hn')
      (fun e => by
        revert hns hn hn' e
        cases row.state <;> cases row'.state <;> simp [NotIntoSynSent, StateNeutral]) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h]
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [StateNeutral]
  case state_sync =>
    dsimp only [Fld.holds] at h ⊢
    intro hf'
    rw [hft] at hf'
    have e := h hf'
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [StateNeutral]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    -- The marker clause's guard: SYN-SENT after the change was SYN-SENT before it.
    have hG : (row.agreed.ecn = .On ∨ row'.state = .SynSent) →
        (row.agreed.ecn = .On ∨ row.state = .SynSent) :=
      fun g => g.imp id (synSent_of_notIntoSynSent hns)
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, fun g => e11 (hG g)⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- A state-blind field holds after SYN-SENT -> SYN-RECEIVED (`CrossingStates`)
that keeps every other part it reads. -/
theorem Fld.state_frame_crossing (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hc : CrossingStates row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  have hft := hasFourTuple_eq_of_crossing hc
  have htw := timeWait_eq_of_crossing hc
  cases f
  all_goals try exact absurd hb Bool.false_ne_true
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by intro h0; rw [h0] at hc; simp [CrossingStates] at hc)
      (fun _ => by revert hc; cases row.state <;> cases row'.state <;> simp [CrossingStates]) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h]
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [CrossingStates]
  case state_sync =>
    dsimp only [Fld.holds] at h ⊢
    intro hf'
    rw [hft] at hf'
    have e := h hf'
    cases hst : row.state <;> cases hst' : row'.state <;> simp_all [CrossingStates]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    -- The marker clause's guard held before the change: the row was in SYN-SENT.
    have hss : row.state = .SynSent := synSent_of_crossing hc
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, fun _ => e11 (Or.inr hss)⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- FIN-WAIT-1 to FIN-WAIT-2: an ACK covering our FIN (RFC 9293 section 3.10.7.4, FIN-WAIT-1
STATE). -/
def FinAckMove : conn.State → conn.State → Bool
  | .FinWait1, .FinWait2 => true
  | _, _ => false

theorem states_of_finAckMove {s s' : conn.State} (h : FinAckMove s s' = true) :
    s = .FinWait1 ∧ s' = .FinWait2 := by
  cases s <;> cases s' <;> simp_all [FinAckMove]

/-- Field `f` holds across FIN-WAIT-1 to FIN-WAIT-2 when every other part it reads is kept: a
`stateBlind` field other than `state_sync` (the only one whose FIN-WAIT-2 test it reads). -/
def Fld.finBlind (f : Fld) : Bool :=
  f.stateBlind && decide (f ≠ .state_sync)

theorem hasFourTuple_eq_of_finAck {s s' : conn.State} (hc : FinAckMove s s' = true) :
    HasFourTuple s' = HasFourTuple s := by
  cases s <;> cases s' <;> simp_all [FinAckMove, HasFourTuple]

theorem timeWait_eq_of_finAck {s s' : conn.State} (hc : FinAckMove s s' = true) :
    (s' = .TimeWait) = (s = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [FinAckMove]

/-- A `finBlind` field holds after FIN-WAIT-1 to FIN-WAIT-2 (`FinAckMove`) that keeps every other
part it reads. -/
theorem Fld.state_frame_fin (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.finBlind = true) (hc : FinAckMove row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  have hft := hasFourTuple_eq_of_finAck hc
  have htw := timeWait_eq_of_finAck hc
  obtain ⟨e1, e2⟩ := states_of_finAckMove hc
  cases f
  all_goals try exact absurd hb (by decide)
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by intro h0; rw [h0] at hc; simp [FinAckMove] at hc)
      (fun e => by revert hc e; cases row.state <;> cases row'.state <;> simp [FinAckMove]) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h, e1, e2]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    exact ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, fun g => e11 (g.imp id (fun h0 => by
      rw [e2] at h0; cases h0))⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- Field `f` needs its own proof across a FIN-WAIT-1 to FIN-WAIT-2 step that changes the parts
`changed` and keeps the log observers `kept`: it is touched (`Fld.Touched`), or it reads the state
and is not `finBlind`. -/
def Fld.TouchedFin (f : Fld) (changed : List Part) (kept : List Obs) : Bool :=
  f.Touched changed kept || (f.rowReads.contains .state && !f.finBlind)

/-- `rowMatchesInc_frame` across FIN-WAIT-1 to FIN-WAIT-2 (`FinAckMove`): the step keeps every part
outside `changed` but the state, and proves the fields `Fld.TouchedFin` leaves. -/
theorem rowMatchesInc_frame_fin {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p ≠ .state → p.Same row row')
    (hmove : FinAckMove row.state row'.state = true)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.TouchedFin changed kept = true →
      f.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.TouchedFin changed kept with
  | true => exact hrest f ht
  | false =>
    simp only [Fld.TouchedFin, Bool.or_eq_false_iff] at ht
    obtain ⟨hu, hs⟩ := ht
    have hlog' : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log hu o ho)
    have h1 := f.log_frame hm hb hlog' (rowMatchesInc_field hm f)
    cases hst : f.rowReads.contains .state
    · refine f.row_frame (fun p hp => hrow p (Fld.untouched_row hu p hp) ?_) h1
      intro e
      subst e
      have : f.rowReads.contains .state = true := List.contains_iff_mem.mpr hp
      rw [hst] at this
      cases this
    · rw [hst, Bool.true_and, Bool.not_eq_false'] at hs
      exact f.state_frame_fin hs hmove
        (fun p hp hne => hrow p (Fld.untouched_row hu p hp) hne) h1

/-- The state moves on the peer's FIN (RFC 9293 section 3.10.7.4, eighth check): ESTABLISHED ->
CLOSE-WAIT, FIN-WAIT-1 -> CLOSING (our FIN not yet acknowledged), FIN-WAIT-1 -> TIME-WAIT (our FIN
acknowledged) and FIN-WAIT-2 -> TIME-WAIT. FIN-WAIT-1 -> FIN-WAIT-2 is `FinAckMove`. -/
def FinMove : conn.State → conn.State → Bool
  | .Established, .CloseWait | .FinWait1, .Closing | .FinWait1, .TimeWait
  | .FinWait2, .TimeWait => true
  | _, _ => false

theorem states_of_finMove {s s' : conn.State} (h : FinMove s s' = true) :
    (s = .Established ∧ s' = .CloseWait) ∨ (s = .FinWait1 ∧ s' = .Closing) ∨
      (s = .FinWait1 ∧ s' = .TimeWait) ∨ (s = .FinWait2 ∧ s' = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [FinMove]

/-- Field `f` holds across the `FinMove` from `s` to `s'` when every other part it reads is kept:
a `stateBlind` field, and not `state_sync` (which reads CLOSING, TIME-WAIT and FIN-WAIT-2) unless
the move is ESTABLISHED -> CLOSE-WAIT. -/
def Fld.finMoveBlind (s s' : conn.State) (f : Fld) : Bool :=
  f.stateBlind && (decide (f ≠ .state_sync) || (StateNeutral s && StateNeutral s'))

/-- A `stateBlind` field other than `state_sync` holds after FIN-WAIT-1 -> CLOSING that keeps every
other part it reads. -/
theorem Fld.state_frame_closing (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hfs : f ≠ .state_sync)
    (e1 : row.state = .FinWait1) (e2 : row'.state = .Closing)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  have hft : HasFourTuple row'.state = HasFourTuple row.state := by rw [e1, e2]; rfl
  have htw : (row'.state = .TimeWait) = (row.state = .TimeWait) := by
    rw [e1, e2]; simp
  cases f
  all_goals try exact absurd hb (by decide)
  all_goals try exact absurd rfl hfs
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by rw [e2]; intro h0; cases h0)
      (fun e => by rw [e2] at e; rcases e with e | e <;> cases e) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h, e1, e2]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    exact ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, fun g => e11 (g.imp id (fun h0 => by
      rw [e2] at h0; cases h0))⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- A `stateBlind` field other than `state_sync` holds after FIN-WAIT-1 or FIN-WAIT-2 -> TIME-WAIT
that keeps every other part it reads: in TIME-WAIT its clauses guarded by `≠ TIME-WAIT` say
nothing. -/
theorem Fld.state_frame_intoTw (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hfs : f ≠ .state_sync)
    (e1 : row.state = .FinWait1 ∨ row.state = .FinWait2) (e2 : row'.state = .TimeWait)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  have h4 : HasFourTuple row.state := by rcases e1 with e | e <;> rw [e] <;> trivial
  have h4' : HasFourTuple conn.State.TimeWait := trivial
  have hntw : row.state ≠ .TimeWait := by rcases e1 with e | e <;> rw [e] <;> exact fun h0 => by cases h0
  cases f
  all_goals try exact absurd hb (by decide)
  all_goals try exact absurd rfl hfs
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h, e2]
    rcases e1 with e | e <;> rw [e]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs] at h ⊢
    intro _
    obtain ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h h4
    exact ⟨e1', e2', e3, e4, e5, e6, e7, fun hne => absurd e2 hne, e9, e10,
      fun g => e11 (g.imp id (fun h0 => by rw [e2] at h0; cases h0))⟩
  case cubic_sync =>
    intro _ hne
    exact absurd e2 hne
  case probe_at_sync =>
    dsimp only [Fld.holds, ProbeAtSync]
    intro _ hne
    exact absurd e2 hne
  case snd_sync =>
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, hs] at h ⊢
    intro _ hlt
    obtain ⟨a1, a2, a3, a4, a5, _, _⟩ := h h4 hlt
    exact ⟨a1, a2, a3, a4, a5, fun hne => absurd e2 hne, fun hne => absurd e2 hne⟩
  case alive_sync =>
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, hs] at h ⊢
    intro _
    obtain ⟨a1, a2, _, _⟩ := h h4
    exact ⟨a1, a2, fun hne => absurd e2 hne, fun hne => absurd e2 hne⟩
  case cong_sync =>
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, hs, h4, h4', e2, hntw, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_implies, false_implies, implies_true,
      true_and, and_true] at h ⊢
    intro hest
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, p, v, r⟩ := h hest
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, p, v,
      fun i x0 m0 b1 b2 b3 b4 => (r i x0 m0 b1 b2 b3 b4).2⟩
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, h4, h4', e2, hntw, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_implies, false_implies, implies_true,
      true_and, and_true] at h ⊢
    with_reducible exact h

/-- A `finMoveBlind` field holds after a `FinMove` that keeps every other part it reads. -/
theorem Fld.state_frame_finMove (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.finMoveBlind row.state row'.state = true) (hc : FinMove row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  simp only [Fld.finMoveBlind, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hb, hb'⟩ := hb
  rcases states_of_finMove hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact f.state_frame hb (by rw [e1]; rfl) (by rw [e2]; rfl) (by rw [e1, e2]; rfl) hs h
  all_goals
    have hfs : f ≠ .state_sync := by
      rcases hb' with hb' | hb'
      · exact hb'
      · rw [e1, e2] at hb'; simp [StateNeutral] at hb'
  · exact f.state_frame_closing hb hfs e1 e2 hs h
  · exact f.state_frame_intoTw hb hfs (Or.inl e1) e2 hs h
  · exact f.state_frame_intoTw hb hfs (Or.inr e1) e2 hs h

/-- Field `f` needs its own proof across a `FinMove` from `s` to `s'` that changes the parts
`changed` and keeps the log observers `kept`: it is touched (`Fld.Touched`), or it reads the state
and is not `finMoveBlind`. -/
def Fld.TouchedFinMove (s s' : conn.State) (f : Fld) (changed : List Part) (kept : List Obs) :
    Bool :=
  f.Touched changed kept || (f.rowReads.contains .state && !f.finMoveBlind s s')

/-- `rowMatchesInc_frame` across a `FinMove`: the step keeps every part outside `changed` but the
state, and proves the fields `Fld.TouchedFinMove` leaves. -/
theorem rowMatchesInc_frame_finMove {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p ≠ .state → p.Same row row')
    (hmove : FinMove row.state row'.state = true)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.TouchedFinMove row.state row'.state changed kept = true →
      f.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.TouchedFinMove row.state row'.state changed kept with
  | true => exact hrest f ht
  | false =>
    simp only [Fld.TouchedFinMove, Bool.or_eq_false_iff] at ht
    obtain ⟨hu, hs⟩ := ht
    have hlog' : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log hu o ho)
    have h1 := f.log_frame hm hb hlog' (rowMatchesInc_field hm f)
    cases hst : f.rowReads.contains .state
    · refine f.row_frame (fun p hp => hrow p (Fld.untouched_row hu p hp) ?_) h1
      intro e
      subst e
      have : f.rowReads.contains .state = true := List.contains_iff_mem.mpr hp
      rw [hst] at this
      cases this
    · rw [hst, Bool.true_and, Bool.not_eq_false'] at hs
      exact f.state_frame_finMove hs hmove
        (fun p hp hne => hrow p (Fld.untouched_row hu p hp) hne) h1

/-- The parts of `f`'s row reads that need case work. -/
def Fld.rowOk (changed : List Part) (s s' : conn.State) (f : Fld) : Bool :=
  f.rowReads.all (fun p => decide (p ∉ changed)) ||
    (f.stateBlind && StateNeutral s && StateNeutral s' && NotIntoSynSent s s' &&
      f.rowReads.all (fun p => decide (p = .state) || decide (p ∉ changed))) ||
    (f.stateBlind && CrossingStates s s' &&
      f.rowReads.all (fun p => decide (p = .state) || decide (p ∉ changed)))

/-- Whether the step keeps `f`'s log reads: `f` is in `keptF`, or `f` is a
field of `Fld.swapFrames` and every group it reads is in `kept`. -/
def Fld.logKept (kept : List Obs) (keptF : List Fld) (f : Fld) : Bool :=
  decide (f ∈ keptF) || (f.swapFrames && f.logReads.all (fun o => decide (o ∈ kept)))

/-- Whether field `f` needs its own proof for a step from state `s` to `s'`
that changes the parts `changed`, keeps the groups `kept` and the log reads of
the fields `keptF`, and (when `acked`) leaves our SYN acknowledged. -/
def Fld.Needs (changed : List Part) (kept : List Obs) (keptF : List Fld) (acked : Bool)
    (s s' : conn.State) (f : Fld) : Bool :=
  !(f.offIn s') && !(acked && f.offAcked) && !(f.logKept kept keptF && f.rowOk changed s s')

/-- The generic producer: a step from `row` with log `inc` to `row'` with log
`inc'` (same record start and pair, any Agreed) and call log `l'` keeps
`RowMatchesInc` when it proves the fields `Fld.Needs` leaves. -/
theorem rowMatchesInc_step {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hsame : inc'.start = inc.start ∧ inc'.pair = inc.pair)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.KeptTo nm l inc l' inc')
    (keptF : List Fld) (hkept : ∀ f ∈ keptF, FieldKept f nm l l' inc inc')
    (acked : Bool)
    (hack : acked = true →
      row'.send.iss.val < row'.send.una.val ∧ row'.send.una.val ≤ row'.send.max.val)
    (hrest : ∀ f : Fld, f.Needs changed kept keptF acked row.state row'.state = true →
      f.holds lwB lwE l' nm row' inc') :
    RowMatchesInc lwB lwE l' nm row' inc' := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases hN : f.Needs changed kept keptF acked row.state row'.state with
  | true => exact hrest f hN
  | false =>
    cases hoff : f.offIn row'.state
    case true => exact f.off_holds hoff
    cases hoa : (acked && f.offAcked)
    case true =>
      simp only [Bool.and_eq_true] at hoa
      exact f.offAcked_holds hoa.2 (hack hoa.1)
    have hk : f.logKept kept keptF = true ∧ f.rowOk changed row.state row'.state = true := by
      simp only [Fld.Needs, hoff, hoa, Bool.not_false, Bool.true_and, Bool.not_eq_false',
        Bool.and_eq_true] at hN
      exact hN
    have h1 : f.holds lwB lwE l' nm row inc' := by
      have hl := hk.1
      simp only [Fld.logKept, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hl
      rcases hl with hF | ⟨hne, hG⟩
      · exact hkept f hF Bf Rn bR bM eR eM lwB lwE row (rowMatchesInc_field hm f)
      · exact f.log_frame_to hne hsame.1 hsame.2 (fun o ho => hlog o (hG o ho))
          (rowMatchesInc_field hm f)
    simp only [Fld.rowOk, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hk
    rcases hk.2 with (hA | ⟨⟨⟨⟨hb, hn⟩, hn'⟩, hns⟩, hB⟩) | ⟨⟨hb, hc⟩, hB⟩
    · exact f.row_frame (fun p hp => hrow p (hA p hp)) h1
    · refine f.state_frame hb hn hn' hns (fun p hp hne => hrow p ?_) h1
      rcases hB p hp with e | e
      · exact absurd e hne
      · exact e
    · refine f.state_frame_crossing hb hc (fun p hp hne => hrow p ?_) h1
      rcases hB p hp with e | e
      · exact absurd e hne
      · exact e

end

/-- After `refine rowMatchesInc_step ... ?_`: one goal per field the step
must prove, the others closed by evaluation. -/
macro "step_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf))

/-- After `refine rowMatchesInc_of_states ... ?_`: one goal per field not vacuous in every
listed state, named by the field. -/
macro "fields_rest" : tactic =>
  `(tactic| (intro f hoff; cases f <;>
    first
    | exact absurd hoff (by decide)
    | (clear hoff; dsimp only [TcpLayerTopFrame.Fld.holds])))

end TcpLayerTopFrame
