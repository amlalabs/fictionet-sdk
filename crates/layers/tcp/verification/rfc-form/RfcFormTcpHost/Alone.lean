import RfcFormTcpHost.Facts4

/-! # A host with one connection

When the rules of an endpoint allow the log of a connection that the program opened, and the host has no other connection, the
host's rules allow it as well (`hostReads_dialled`). -/

set_option autoImplicit false

namespace TcpProtoSpec.HostForm

open TcpProtoSpec Lookup PrivateHelpers

variable {Message : Type} {p : Pair Address} {a : Agreed} {log : List (Entry Message)}

/-- The entry `e` of a connection on `p` that the program opened. -/
def dialledEntry (p : Pair Address) (e : Entry Message) : Tagged Message where
  pair := some p
  opens := match e with
    | .user _ (.openActive ..) => some (.active p.localSocket.port p.remoteSocket)
    | _ => none
  ev := .entry e

/-- The connection on `p` with the log `log`. -/
def dialled (p : Pair Address) (a : Agreed) (log : List (Entry Message)) : Inc Message where
  start := .fresh
  carried := []
  own := log.map .entry
  agreed := a
  pair := p

/-- `e` is of a connection on `p` that the program opened and that has not ended: a segment is for its ports and its address, and
IP did not say of it that TCP takes none so addressed. ICMP errors are left out, and of
what the wire's rules read beside segments all but a congestion window that was reduced. -/
def DialledOn (p : Pair Address) : Entry Message → Prop
  | .sent x more => x.seg.header.srcPort = p.localSocket.port ∧ x.seg.header.dstPort = p.remoteSocket.port ∧
      more.localAddress = p.localSocket.address
  | .received x more => x.seg.header.dstPort = p.localSocket.port ∧ x.seg.header.srcPort = p.remoteSocket.port ∧
      more.localAddress = p.localSocket.address ∧ discardsIngress x.arrival = false
  | .wire (.cwndReduced _) => True
  | .user _ (.openPassive ..) | .refused .. | .optionReset .. | .icmp .. | .wire _ => False
  | _ => True

theorem dialled_log : entries (dialled p a log).log = log := by
  simp only [dialled, Conn.log, List.nil_append]
  induction log with
  | nil => rfl
  | cons e _ ih => simp [entries, ih]

/-- Which connections a record has does not depend on what it listens for. -/
theorem stateOf_tcbs (cs : List (Inc Message)) (k : Nat) (aw : Option (Awaits Address)) :
    (stateOf cs k aw).tcbs = (stateOf cs k none).tcbs := by
  unfold stateOf; repeat' split
  all_goals rfl

/-- Such an entry names the ports and the address of `p`. -/
theorem DialledOn.fits {e : Entry Message} (on : DialledOn p e) : Fits p (dialledEntry p e) := by
  cases e with
  | user _ call => cases call <;> simp_all [Fits, dialledEntry, Ev.ends, Ev.openCall, OpensOk, DialledOn]
  | _ => simp_all [Fits, dialledEntry, Ev.ends, Ev.openCall, OpensOk, DialledOn]

/-- **The host's rules allow the log of its one connection**, when the program opened it, the rules of an endpoint allow it and it has
not ended. The host looks for the connection of a segment that came, so it must have one by then (`known`). -/
theorem hostReads_dialled {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm nm : Nat} {cfg : EndpointConfig}
    {net : Network} {cookies : Option Cookie.Tag} (over : network p = some net)
    (ok : EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg a log) (lives : ended (proj log) = false)
    (on : ∀ e ∈ log, DialledOn p e)
    (known : ∀ i x more, log[i]? = some (.received x more) → (stateOf [dialled p a log] i none).tcbs = [p]) :
    HostReads cfgOf secret tolPpm cfg ((log.map (dialledEntry p)).map (.conn nm)) (fun n => if n = nm then [dialled p a log] else [])
      cookies := by
  have at_ {i : Nat} {e : HostEv Message} (found : ((log.map (dialledEntry p)).map (HostEv.conn nm))[i]? = some e) :
      ∃ x, log[i]? = some x ∧ e = .conn nm (dialledEntry p x) := by
    simp only [List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at found
    obtain ⟨x, inside, rfl⟩ := found
    exact ⟨x, inside, rfl⟩
  have one {l : List (HostEv Message)} {n : Nat} {q : Pair Address}
      (inside : q ∈ (recordAt (fun n => if n = nm then [dialled p a log] else []) l n).tcbs) : n = nm := by
    by_contra other
    simp [recordAt, stateOf, current, other] at inside
  have running : ended (dialled p a log).proto = false := by rw [Conn.proto, dialled_log]; exact lives
  have entry_ok {x : Entry Message} (inside : x ∈ log) : (Ev.entry x).Ok net := by
    have := on x inside
    cases x <;> trivial
  have times : ((log.map (dialledEntry p)).map Tagged.ev).Pairwise fun x y => ∀ tx ty, x.time = some tx → y.time = some ty → tx ≤ ty := by
    rw [List.map_map, List.pairwise_map, List.pairwise_iff_getElem]
    rintro i j first second before _ _ ⟨⟩ ⟨⟩
    exact ok.2.1 i j before _ _ (List.getElem?_eq_getElem first) (List.getElem?_eq_getElem second)
  refine ⟨fun n named => ?_, ?_⟩
  · obtain ⟨_, inside, rfl⟩ := List.mem_map.mp (names_conn nm _ ▸ named)
    rw [subLog_conn]
    simp only [↓reduceIte]
    have reads : RecReads (ownConfig cfgOf nm) secret tolPpm cfg (log.map (dialledEntry p)) [dialled p a log] := by
      refine ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, trivial, fun c last over_ => ?_, ?_, times, fun k x found => ?_, fun c mem => ?_⟩
      · obtain rfl : dialled p a log = c := Option.some.inj last
        rw [running] at over_; cases over_
      · simp [dialled, dialledEntry]
      · obtain ⟨e, inside, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ found)
        obtain ⟨short, -⟩ := List.getElem?_eq_some_iff.mp inside
        refine ⟨_, by simp [incAt, dialled, short]; rfl, fun _ same => (Option.some.inj same).symm, fun _ => rfl, (on e (List.mem_of_getElem? inside)).fits⟩
      · obtain rfl := List.mem_singleton.mp mem
        refine ⟨net, over, fun e inside => ?_, ?_⟩
        · obtain ⟨_, logged, rfl⟩ := List.mem_map.mp inside
          exact entry_ok logged
        · have plain : (dialled p a log).own.any Ev.isRebuilt = false := by simp [dialled, Ev.isRebuilt]
          rw [dialled_log, plain]
          exact ok
    refine recReads_replace_handedOff (fun _ _ _ => rfl) ((recReads_iff_of_all_none fun c mem => ?_).mpr reads)
    refine hostStaleOffer_one_record_agree (cfgOf := ownConfig cfgOf nm) (secret := secret) (tolPpm := tolPpm) ?_ c (by simpa using mem)
    intro c mem
    obtain rfl : c = dialled p a log := by simpa using mem
    exact ⟨net, by rw [Conn.proto, dialled_log]; exact ok.valid_trace⟩
  · refine ⟨fun i e found => ?_, ⟨fun i n x found open_ => ?_, fun i t l la found => ?_⟩, fun i n m q other first second => ?_,
      fun i n x t l b r q found _ _ m other inside => ?_, fun n named k c found over_ => ?_, ?_, fun i n x t found handed => ?_,
      fun i n x r m found rebuilt => ?_, fun i n x e found rebuilt => ?_⟩
    · obtain ⟨x, inside, rfl⟩ := at_ found
      have is := on x (List.mem_of_getElem? inside)
      cases x
      case wire e => cases e <;> trivial
      all_goals try trivial
      rename_i x more
      obtain ⟨short, -⟩ := List.getElem?_eq_some_iff.mp inside
      have state := known i x more inside
      have tcbs : (recordAt (fun n => if n = nm then [dialled p a log] else [])
          (((log.map (dialledEntry p)).map (HostEv.conn nm)).take i) nm).tcbs = [p] := by
        rw [recordAt, stateOf_tcbs, ← List.map_take, subLog_conn]
        simpa [min_eq_left short.le] using state
      have same : pairOf p x = p := by rw [pairOf, is.1, is.2.1]
      refine ⟨.tcb p, ⟨is.2.2.2, same.symm, ?_⟩, tcbs, fun _ no => by cases no⟩
      rw [same]
      refine List.mem_flatMap.mpr ⟨nm, ?_, by rw [tcbs]; exact List.mem_singleton_self p⟩
      rw [← List.map_take, mem_names_conn]
      intro none_
      rcases i with _ | i
      · rw [show stateOf [dialled p a log] 0 none = ⟨[], []⟩ from rfl] at state; cases state
      · simp [List.take_eq_nil_iff] at none_; simp [none_] at inside
    · obtain ⟨t, la, open_⟩ := open_
      obtain ⟨y, inside, same⟩ := at_ found
      cases same
      cases open_
      exact (on _ (List.mem_of_getElem? inside)).elim
    · obtain ⟨_, -, no⟩ := at_ found; cases no
    · exact other ((one first).trans (one second).symm)
    · obtain ⟨_, -, same⟩ := at_ found
      cases same
      exact other (one inside)
    · dsimp only at found
      split at found
      · obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? found)
        rw [running] at over_; cases over_
      · cases found
    · rw [List.pairwise_map] at times ⊢; exact times
    · obtain ⟨y, inside, same⟩ := at_ found
      cases same
      cases handed
      exact (on _ (List.mem_of_getElem? inside)).elim
    all_goals
      obtain ⟨_, -, same⟩ := at_ found
      cases same
      cases rebuilt

end TcpProtoSpec.HostForm
