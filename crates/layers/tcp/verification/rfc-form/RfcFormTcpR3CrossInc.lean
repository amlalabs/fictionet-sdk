import RfcFormTcpR3Traces

/-! # Witnesses: timestamps across incarnations and `localAddress` -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## (`m9` upgraded): Cross-incarnation timestamp monotonicity & `localAddress` consistency -/

/-- Incarnation 1 validly opens passively, closes, and ends via `.userClose` at `t = 100`. -/
private def inc1At100 : Conn Unit := ⟨.fresh, exWireAgreed, [], passiveClosedEvs 100⟩

/-- Incarnation 2 starts fresh at `t = 150 ≥ 100` (monotonic). -/
private def inc2At150 : Conn Unit := ⟨.fresh, exWireAgreed, [], [evOpenPassive 150]⟩

/-- Incarnation 2 starts fresh at `t = 50 < 100` (non-monotonic). -/
private def inc2At50 : Conn Unit := ⟨.fresh, exWireAgreed, [], [evOpenPassive 50]⟩

/-- All 7 non-timestamp clauses of `Reads` hold for `[inc1At100, inc2]` for ANY `t2`
(proving that `Linked`, `Reopens`, last-log, `Ev.Ok`, and FULL `EndpointTrace`
hold for both incarnations). -/
private theorem r3m5_two_inc_non_time_clauses (t2 : Nat) :
    let inc2 : Conn Unit := ⟨.fresh, exWireAgreed, [], [evOpenPassive t2]⟩
    let cs : List (Conn Unit) := [inc1At100, inc2]
    let log : List (Ev Unit) := passiveClosedEvs 100 ++ [evOpenPassive t2]
    (∃ c rest, cs = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
    Linked none cs ∧ Reopens exWireCfgOf 0 net12 0 cs ∧
    (∀ c, cs.getLast? = some c → ended c.proto = true → nextStart c = .fresh) ∧
    log = (cs.map Conn.own).flatten ∧
    (∀ e ∈ log, e.Ok net12) ∧
    ∀ c ∈ cs, EndpointTrace exWireCfgOf 0 net12 0 ecfg c.agreed (entries c.log)
      c.start.isReopened := by
  refine ⟨⟨inc1At100, [⟨.fresh, exWireAgreed, [], [evOpenPassive t2]⟩], rfl, rfl, rfl⟩,
    ⟨⟨rfl, Or.inl rfl, rfl⟩, trivial⟩,
    ⟨fun h => Start.noConfusion h, trivial⟩,
    ?_, rfl, ?_, ?_⟩
  · intro c hc hend
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hpr : (⟨.fresh, exWireAgreed, [], [evOpenPassive t2]⟩ : Conn Unit).proto = [] := rfl
    rw [hpr, ended_nil] at hend; cases hend
  · intro e he
    simp only [passiveClosedEvs, evOpenPassive, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> trivial
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact endpointTrace_passive_closed 100
    · exact endpointTrace_passive_only t2

/-- Positive witness: genuine two-incarnation log with
non-decreasing timestamps (`t = 100` then `t = 150`) satisfies FULL
`(TcpProtoSpec.form ...).Allowed`. -/
theorem r3m5_pos_two_inc_allowed :
    (TcpProtoSpec.form Unit exWireCfgOf 0 net12 0 ecfg).Allowed
      (passiveClosedEvs 100 ++ [evOpenPassive 150]) := by
  obtain ⟨hfirst, hlink, hreop, hlast, hlog, hok, htr⟩ := r3m5_two_inc_non_time_clauses 150
  refine ⟨[inc1At100, inc2At150], hfirst, hlink, hreop, fun c hc hend => Or.inl (hlast c hc hend), hlog, ?_, hok,
    fun c hc => ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg c.agreed
      (entries c.log) c.start.isReopened).mp (htr c hc)).1.withCookie _⟩
  simp only [passiveClosedEvs, List.cons_append, List.nil_append]
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil)))
  · intro b hb ta tb hta htb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;>
    · simp only [Ev.time, Entry.time, Event.time, evOpenPassive, Option.some.injEq] at hta htb; omega
  · intro b hb ta tb hta htb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;>
    · simp only [Ev.time, Entry.time, Event.time, evOpenPassive, Option.some.injEq] at hta htb; omega
  · intro b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [Ev.time, Entry.time, Event.time, evOpenPassive, Option.some.injEq] at hta htb; omega
  · intro _ hb; cases hb

/-- Negative witness part 1: the genuine two-incarnation
log `[inc1At100, inc2At50]` satisfies EVERY non-timestamp clause of `Reads`
(including `Linked`, `Reopens`, and FULL `EndpointTrace` for both incarnations),
so ONLY the cross-incarnation `Pairwise` timestamp clause rejects it. -/
theorem r3m5_neg_two_inc_only_pairwise_fails :
    (∃ c rest, [inc1At100, inc2At50] = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
    Linked none [inc1At100, inc2At50] ∧
    Reopens exWireCfgOf 0 net12 0 [inc1At100, inc2At50] ∧
    (∀ c ∈ [inc1At100, inc2At50],
      EndpointTrace exWireCfgOf 0 net12 0 ecfg c.agreed (entries c.log) c.start.isReopened) ∧
    ¬ (TcpProtoSpec.form Unit exWireCfgOf 0 net12 0 ecfg).Allowed
        (passiveClosedEvs 100 ++ [evOpenPassive 50]) := by
  obtain ⟨hfirst, hlink, hreop, -, -, -, htr⟩ := r3m5_two_inc_non_time_clauses 50
  refine ⟨hfirst, hlink, hreop, htr, ?_⟩
  rintro ⟨_, hreads⟩
  have hpw := hreads.2.2.2.2.2.1
  simp only [passiveClosedEvs, List.cons_append, List.nil_append, List.pairwise_cons] at hpw
  have hmem : evOpenPassive 50 ∈
      [.entry (.user 100 .close), .entry (.wire (.closed 100 .userClose)), evOpenPassive 50] := by
    simp
  have hle := hpw.1 (evOpenPassive 50) hmem 100 50 rfl rfl
  omega

/-- Negative witness: decreasing timestamps across incarnations
on a host record violate `(HostForm.form ...).Allowed` for EVERY `cs`. -/
private def r3m5NegTimeHostLog : List (HostEv Unit) :=
  (passiveClosedEvs 100 ++ [evOpenPassive 50]).map fun e => .conn 1 ⟨some p1, none, e⟩

theorem r3m5_neg_host_decreasing_timestamps_not_allowed :
    ¬ (HostForm.form Unit (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg).Allowed r3m5NegTimeHostLog := by
  rintro ⟨_, -, hrules⟩
  have hpw := hrules.2.2.2.2.2.1
  simp only [r3m5NegTimeHostLog, passiveClosedEvs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.pairwise_cons] at hpw
  have hmem : HostEv.conn 1 ⟨some p1, none, evOpenPassive 50⟩ ∈
      [ HostEv.conn 1 ⟨some p1, none, .entry (.user 100 .close)⟩
      , HostEv.conn 1 ⟨some p1, none, .entry (.wire (.closed 100 .userClose))⟩
      , HostEv.conn 1 ⟨some p1, none, evOpenPassive 50⟩ ] := by
    simp
  have hle := hpw.1 (.conn 1 ⟨some p1, none, evOpenPassive 50⟩) hmem 100 50 rfl rfl
  omega

/-- A 20-byte fixed-header TCP RST segment (srcPort = 80, dstPort = 12345, DO = 5, RST = 1)
with valid IPv4 TCP checksum over `net12`. -/
private def rstBytesZero : Bytes :=
  beBytes 2 80 ++ beBytes 2 12345 ++ beBytes 4 0 ++ beBytes 4 0 ++
    [0x50, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def rstChecksum : Nat := computedChecksum net12 rstBytesZero

private def rstBytes : Bytes :=
  (rstBytesZero.set 16 (UInt8.ofNat (rstChecksum / 256))).set 17 (UInt8.ofNat (rstChecksum % 256))

private def rstSeg : Segment :=
  { header := parseHeader rstBytes, options := [], data := [] }

private def mkRstArriving (reportedLocal : AddressesRoutes.Address) : Arriving :=
  { source := addr2
    destination := addr1
    s := { bytes := rstBytes
           facts := { segment := (), broadcastDestination := false, sourceValid := true
                      more := false, ce := false, returnRoute := none }
           ip := { localAddress := reportedLocal, ipOptions := [], diffserv := 0 } }
    seg := rstSeg }

private def mkDiscardSegIn (reportedLocal : AddressesRoutes.Address) : SegmentIn :=
  { bytes := []
    facts := { segment := (), broadcastDestination := false, sourceValid := true
               more := false, ce := false, returnRoute := none }
    ip := { localAddress := reportedLocal, ipOptions := [], diffserv := 0 } }

private theorem rstBytes_received :
    Received net12 rstBytes (.accept rstSeg) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, by decide +kernel, ?_⟩
  have hopt : optionArea rstBytes = [] := by decide +kernel
  rw [hopt]
  exact OptionsTolerated.nil

private theorem rstArriving_accepted (reportedLocal : AddressesRoutes.Address) :
    (mkRstArriving reportedLocal).Accepted :=
  ⟨net12, rfl, rstBytes_received⟩

/-- Positive witness (`.closed` event): `a.s.ip.localAddress = a.destination`
satisfies `HostForm.EvOk`. -/
theorem r3m5_pos_closed_localAddress_evOk {mmsS : TcpProtoSpec.IpVersion → Nat} :
    EvOk mmsS (fun _ => ([] : List (Inc Unit))) []
      (.closed 10 (mkRstArriving addr1) none) := by
  refine ⟨rfl, rstArriving_accepted addr1, trivial, ?_⟩
  refine ⟨by simp [held, names], by simp [held, names], ?_⟩
  have hrst : (mkRstArriving addr1).arrival.segment.header.flags.rst = true := by decide +kernel
  simp [ClosedOk, hrst]

/-- Positive witness (`.discarded` event): `s.ip.localAddress = dst`
satisfies `HostForm.EvOk`. -/
theorem r3m5_pos_discarded_localAddress_evOk {mmsS : TcpProtoSpec.IpVersion → Nat} :
    EvOk mmsS (fun _ => ([] : List (Inc Unit))) []
      (.discarded 20 addr2 addr1 (mkDiscardSegIn addr1) .tooShort) := by
  refine ⟨rfl, net12, rfl, ?_⟩
  change ([] : Bytes).length < fixedHeaderLen
  decide

private def r3m5PosHostLog : List (HostEv Unit) :=
  [ .closed 10 (mkRstArriving addr1) none
  , .discarded 20 addr2 addr1 (mkDiscardSegIn addr1) .tooShort ]

/-- Positive witness (whole host): non-decreasing timestamps (`10 ≤ 20`) across
host events together with matching `localAddress = destination` / `dst` satisfy full
`HostForm.HostRules`. -/
theorem r3m5_pos_hostRules_monotonic_and_localAddress {mmsS : TcpProtoSpec.IpVersion → Nat} :
    HostRules mmsS r3m5PosHostLog (fun _ => []) := by
  refine ⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?toListen, ?times, ?handOff,
      ?cookieOpens⟩
  · intro i e hi
    match i with
    | 0 => simp [r3m5PosHostLog] at hi; subst hi; exact r3m5_pos_closed_localAddress_evOk (mmsS := mmsS)
    | 1 => simp [r3m5PosHostLog] at hi; subst hi; exact r3m5_pos_discarded_localAddress_evOk (mmsS := mmsS)
    | i + 2 => simp [r3m5PosHostLog] at hi
  · intro i _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro i _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro _ _ _ _ _ h1; simp [recordAt, stateOf, current] at h1
  · intro i _ _ _ _ _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro _ hnm; simp [r3m5PosHostLog, names] at hnm
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ hb => by cases hb) List.Pairwise.nil)
    intro b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp [HostEv.time] at hta htb; omega
  · intro i nm x t hi hev
    match i with
    | 0 | 1 => simp [r3m5PosHostLog] at hi
    | i + 2 => simp [r3m5PosHostLog] at hi
  · refine (cookieOpensOk_none_iff _ _).mpr ?_
    intro i nm x e hi hev
    match i with
    | 0 | 1 => simp [r3m5PosHostLog] at hi
    | i + 2 => simp [r3m5PosHostLog] at hi

/-- Negative witness (`.closed` mismatch): `a.s.ip.localAddress ≠ a.destination`
violates `HostForm.EvOk`. -/
theorem r3m5_neg_closed_localAddress_mismatch_violates_evOk {mmsS : TcpProtoSpec.IpVersion → Nat}
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk mmsS cs pre (.closed 10 (mkRstArriving addr2) none) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

/-- Negative witness (`.discarded` mismatch): `s.ip.localAddress ≠ dst`
violates `HostForm.EvOk`. -/
theorem r3m5_neg_discarded_localAddress_mismatch_violates_evOk {mmsS : TcpProtoSpec.IpVersion → Nat}
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk mmsS cs pre (.discarded 20 addr2 addr1 (mkDiscardSegIn addr2) .tooShort) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

end R3Witnesses
end TcpProtoSpec
