import ModbusServerWitness

set_option autoImplicit false

/-!
# The client rules: a client that meets them, and its transactions end

`act` is a concrete Modbus TCP client written from [TCP] 4.4.1 (figures 11
and 12) and 4.2.1: on a user demand it builds the request ADU with a fresh
Transaction Identifier and sends it, on a response it confirms the pending
transaction positively or negatively, on a timer it retries or gives up,
on a send error it gives up, and it accepts the server's close.

* `Inv` holds in every state the rules reach (`inv_initial`, `inv_step`).
* Never stuck: from every such state, every event has a step the rules
  allow (`act_step`); for a user demand the request is one the user
  application can make, which [TCP] 4.4.1.2 puts on it ("The user
  application that initiates the demand has to provide all required
  information which enables the Client to encode the request").
* Do-nothing: a client that sends nothing on a demand, or confirms nothing
  on a response to a pending transaction, does not meet the rules
  (`demand_acts`, `response_acts`).
* Liveness: [APP] 7 and [TCP] 4.4.1.1 promise that a request ends with a
  confirmation ("The client program will eventually process a timeout
  condition for the request"). Under timers that fire while a transaction
  is pending, every run without new demands empties the pending list
  (`drains`), and every transaction that leaves it is confirmed or retried
  (`step_confirms`). `drains_example` is a run that meets the premises.
-/

namespace Modbus.ClientWitness

open Modbus Modbus.RoundTrip

set_option maxRecDepth 100000

/-! ## What a positive Read Device Identification confirmation says -/

theorem decodeDiagResponse_diag {d : DiagRequest} {sub : Nat} {data : Bytes} {r : NormalResponse}
    (h : decodeDiagResponse d sub data = .ok r) : ∃ x, r = .diagnostics x := by
  cases d <;> unfold decodeDiagResponse at h <;> simp only at h <;> split_ifs at h <;>
    (try (repeat' split at h)) <;> cases h <;> exact ⟨_, rfl⟩

theorem decodeNormal_devId {req : Request} {pdu d : Bytes} {dr : DevIdResponse}
    (h : decodeNormal req pdu d = .ok (.readDeviceIdentification dr)) :
    ∃ obj, req = .readDeviceIdentification dr.code obj ∧
      (dr.code ≠ .specific → dr.objects ≠ [] ∧
        (dr.objects.head?.map Prod.fst = some obj ∨ (2 < obj ∧ dr.objects.head?.map Prod.fst = some 0))) := by
  cases req
  case readDeviceIdentification code obj =>
    refine ⟨obj, ?_⟩
    simp only [decodeNormal] at h
    split at h
    · split_ifs at h with h1 h2 h3 h4
      all_goals (split at h <;> try cases h)
      all_goals (split_ifs at h with h10 h11 h12 h13 h14; try cases h)
      refine ⟨rfl, fun hc => ?_⟩
      by_contra hn
      exact h13 ⟨hc, fun hh => hn ⟨hh.1, hh.2.2.1⟩⟩
    · cases h
  case diagnostics dq =>
    simp only [decodeNormal] at h
    split at h
    · obtain ⟨x, hx⟩ := decodeDiagResponse_diag h; cases hx
    · cases h
  all_goals
    simp only [decodeNormal] at h
    repeat' split at h
    all_goals cases h

theorem decodeResponse_normal_inv {req : Request} {pdu : Bytes} {w : NormalResponse}
    (h : decodeResponse req pdu = .ok (.normal w)) :
    ∃ fcb d, pdu = fcb :: d ∧ decodeNormal req pdu d = .ok w := by
  cases pdu with
  | nil => simp only [decodeResponse] at h; split at h <;> split_ifs at h
  | cons fcb d =>
    refine ⟨fcb, d, rfl, ?_⟩
    simp only [decodeResponse] at h
    split_ifs at h
    · cases hn : decodeNormal req (fcb :: d) d with
      | error e => rw [hn] at h; cases h
      | ok w' => rw [hn] at h; cases h; rfl
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

theorem decodeResponse_devId {req : Request} {pdu : Bytes} {dr : DevIdResponse}
    (h : decodeResponse req pdu = .ok (.normal (.readDeviceIdentification dr))) :
    ∃ obj, req = .readDeviceIdentification dr.code obj ∧
      (dr.code ≠ .specific → dr.objects ≠ [] ∧
        (dr.objects.head?.map Prod.fst = some obj ∨ (2 < obj ∧ dr.objects.head?.map Prod.fst = some 0))) := by
  obtain ⟨_, _, _, hn⟩ := decodeResponse_normal_inv h
  exact decodeNormal_devId hn

theorem clientReceive_spec {pending : List Txn} {a : Adu} {t : Txn} {cf : Confirmation}
    (h : clientReceive pending a = .confirmation t cf) :
    t ∈ pending ∧ t.tid = a.transactionId ∧ ∀ r, cf = .positive r → decodeResponse t.req a.pdu = .ok r := by
  unfold clientReceive at h
  split at h
  · cases h
  · rename_i t' hf
    have hm := List.mem_of_find?_eq_some hf
    have ht := List.find?_some hf
    simp only [decide_eq_true_eq] at ht
    have conf : ∀ r, confirm t'.req a.pdu = .positive r → decodeResponse t'.req a.pdu = .ok r := by
      intro r hr
      unfold confirm at hr
      split at hr
      · cases hr; assumption
      · cases hr
    repeat' split at h
    all_goals
      cases h
      first | exact ⟨hm, ht, fun r hr => by cases hr⟩ | exact ⟨hm, ht, conf⟩

theorem receive_spec {c : Client} {a : Adu} {t : Txn} {cf : Confirmation}
    (h : c.receive a = .confirmation t cf) :
    t ∈ c.pending ∧ t.tid = a.transactionId ∧
      ∀ r, cf = .positive r → decodeResponse t.req a.pdu = .ok r ∧
        ∀ dr, r = .normal (.readDeviceIdentification dr) → dr.code ≠ .specific →
          DevIdStreamOk (c.deviceIdReceived t dr) dr = true := by
  unfold Client.receive at h
  cases hc : clientReceive c.pending a with
  | discard => rw [hc] at h; cases h
  | confirmation t' cf' =>
    obtain ⟨hm, ht, hd⟩ := clientReceive_spec hc
    rw [hc] at h
    split at h
    · rename_i t'' dr heq
      cases heq
      dsimp only at h
      split_ifs at h with hk
      · cases h; exact ⟨hm, ht, fun r hr => by cases hr⟩
      · cases h
        refine ⟨hm, ht, fun r hr => ?_⟩
        cases hr
        refine ⟨hd _ rfl, fun dr' hdr hcode => ?_⟩
        cases hdr
        by_contra hn
        exact hk ⟨hcode, by simpa using hn⟩
    · rename_i hres
      cases h
      refine ⟨hm, ht, fun r hr => ⟨hd r hr, fun dr hdr _ => ?_⟩⟩
      subst hr; subst hdr
      exact absurd rfl (hres t dr)

/-! ## The invariant of the reachable client states -/

/-- What holds in every client state the rules reach from a new client:
the client is well formed, no transaction has more retries than allowed,
each pending transaction was sent to a target with a Unit Identifier, each
pending identification stream request continues its stream's previous
response, and one stream has at most one request pending ([TCP] 4.4.1.2,
figure 11; [APP] 6.21). -/
structure Inv (c : Client) : Prop where
  wf : c.WellFormed
  retries : ∀ t ∈ c.pending, t.retries ≤ c.maxRetries
  unit : ∀ t ∈ c.pending, ∃ u, UnitIdOk t.target u
  cont : ∀ t ∈ c.pending, ∀ code obj, t.req = .readDeviceIdentification code obj →
    DevIdContinuation (c.previousDeviceId t.operation t.target t.req) code obj
  single : ∀ t ∈ c.pending, ∀ u ∈ c.pending, t.tid ≠ u.tid → t.operation = u.operation →
    t.target = u.target → ∀ code o1 o2, code ≠ .specific →
      t.req = .readDeviceIdentification code o1 → u.req ≠ .readDeviceIdentification code o2

theorem inv_initial {c : Client} (h : ClientInitial c) : Inv c := by
  obtain ⟨hw, hp, -, -⟩ := h
  refine ⟨hw, ?_, ?_, ?_, ?_⟩ <;> simp [hp]

theorem previousDeviceId_congr {c c' : Client} (h : c'.deviceIdStreams = c.deviceIdStreams)
    (op : Nat) (tg : UnitTarget) (req : Request) :
    c'.previousDeviceId op tg req = c.previousDeviceId op tg req := by
  simp only [Client.previousDeviceId, Client.deviceIdStream, h]

theorem mem_without {c : Client} {t u : Txn} : u ∈ c.without t ↔ u ∈ c.pending ∧ u.tid ≠ t.tid := by
  simp [Client.without]

/-- The stream key of a request. -/
def streamKey (op : Nat) (tg : UnitTarget) (code : ReadDevIdCode) (p : DeviceIdStream) : Bool :=
  p.operation = op && p.target = tg && p.previous.code = code

theorem deviceIdStream_devId (c : Client) (op : Nat) (tg : UnitTarget) (code : ReadDevIdCode) (o : Nat) :
    c.deviceIdStream op tg (.readDeviceIdentification code o) =
      c.deviceIdStreams.find? (streamKey op tg code) := rfl

theorem find?_filter_of {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: l => by
    by_cases hq : q x = true
    · by_cases hp : p x = true
      · simp [hq, hp]
      · simp [hq, hp, find?_filter_of p q h l]
    · have hp : p x = false := by
        cases hpx : p x
        · rfl
        · exact absurd (h x hpx) hq
      simp [hq, hp, find?_filter_of p q h l]

/-- A response for one stream leaves every other stream's continuation as
it was. -/
theorem remember_other (c : Client) (t : Txn) (r : Response) (op : Nat) (tg : UnitTarget)
    (code : ReadDevIdCode)
    (hne : ∀ dr, r = .normal (.readDeviceIdentification dr) → dr.code ≠ .specific →
      ¬ (op = t.operation ∧ tg = t.target ∧ code = dr.code)) :
    (c.rememberDeviceId t r).find? (streamKey op tg code) =
      c.deviceIdStreams.find? (streamKey op tg code) := by
  unfold Client.rememberDeviceId
  split
  · rename_i dr
    split
    · rfl
    · rename_i hsp
      have hk := hne dr rfl hsp
      have hsub : ∀ x, streamKey op tg code x = true →
          (!(x.operation = t.operation && x.target = t.target && x.previous.code = dr.code)) = true := by
        intro x hx
        simp only [streamKey, Bool.and_eq_true, decide_eq_true_eq] at hx
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_contra hc
        push Not at hc
        exact hk ⟨hx.1.1 ▸ hc.1.1, hx.1.2 ▸ hc.1.2, hx.2 ▸ hc.2⟩
      split
      · rw [List.find?_cons]
        have : streamKey op tg code ⟨t.operation, t.target, dr, c.deviceIdReceived t dr⟩ = false := by
          simp only [streamKey, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_contra hc
          push Not at hc
          exact hk ⟨hc.1.1.symm, hc.1.2.symm, hc.2.symm⟩
        rw [this]
        exact find?_filter_of _ _ hsub _
      · exact find?_filter_of _ _ hsub _
  · rfl

theorem send_facts {pending : List Txn} {maxT : Nat} {target : UnitTarget} {req : Request} {a : Adu}
    {prev : Option DevIdResponse} {op : Nat} (h : ClientSend pending maxT target req a prev op) :
    UnitIdOk target a.unitId ∧
      ∀ code obj, req = .readDeviceIdentification code obj → DevIdContinuation prev code obj ∧
        (code ≠ .specific → ∀ t ∈ pending, t.operation = op → t.target = target →
          ∀ other, t.req ≠ .readDeviceIdentification code other) := by
  obtain ⟨-, -, -, -, hu, -, hm⟩ := h
  refine ⟨hu, fun code obj hr => ?_⟩
  subst hr
  exact hm

/-- The pending list shrank and the streams did not change. -/
theorem inv_sub {c c' : Client} (h : Inv c) (hw : c'.WellFormed) (hm : c'.maxRetries = c.maxRetries)
    (hs : c'.deviceIdStreams = c.deviceIdStreams) (hp : ∀ u ∈ c'.pending, u ∈ c.pending) : Inv c' := by
  refine ⟨hw, fun t ht => hm ▸ h.retries t (hp t ht), fun t ht => h.unit t (hp t ht), ?_, ?_⟩
  · intro t ht code obj hr
    rw [previousDeviceId_congr hs]
    exact h.cont t (hp t ht) code obj hr
  · intro t ht u hu
    exact h.single t (hp t ht) u (hp u hu)

/-- A transaction was added to a shrunk pending list and the streams did
not change. -/
theorem inv_cons {c c' : Client} (h : Inv c) (hw : c'.WellFormed) (hm : c'.maxRetries = c.maxRetries)
    (hs : c'.deviceIdStreams = c.deviceIdStreams) (new : Txn) (rest : List Txn)
    (hp : c'.pending = new :: rest) (hrest : ∀ u ∈ rest, u ∈ c.pending)
    (hr : new.retries ≤ c.maxRetries) (hu : ∃ u, UnitIdOk new.target u)
    (hc : ∀ code obj, new.req = .readDeviceIdentification code obj →
      DevIdContinuation (c.previousDeviceId new.operation new.target new.req) code obj ∧
        (code ≠ .specific → ∀ t ∈ rest, t.operation = new.operation → t.target = new.target →
          ∀ other, t.req ≠ .readDeviceIdentification code other)) : Inv c' := by
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hp] at ht
    rw [hm]
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hr
    · exact h.retries t (hrest t ht)
  · intro t ht
    rw [hp] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hu
    · exact h.unit t (hrest t ht)
  · intro t ht code obj hreq
    rw [hp] at ht
    rw [previousDeviceId_congr hs]
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (hc code obj hreq).1
    · exact h.cont t (hrest t ht) code obj hreq
  · intro t ht u hu' htu hop htg code o1 o2 hsp h1 h2
    rw [hp] at ht hu'
    rcases List.mem_cons.1 ht with rfl | ht2 <;> rcases List.mem_cons.1 hu' with rfl | hu2
    · exact htu rfl
    · exact (hc code o1 h1).2 hsp u hu2 hop.symm htg.symm o2 h2
    · exact (hc code o2 h2).2 hsp t ht2 hop htg o1 h1
    · exact h.single t (hrest t ht2) u (hrest u hu2) htu hop htg code o1 o2 hsp h1 h2

theorem retry_facts {c c' : Client} {t : Txn} {acts : List ClientAction} (h : Inv c)
    (hw : c'.WellFormed) (hm : c'.maxRetries = c.maxRetries)
    (hs : c'.deviceIdStreams = c.deviceIdStreams) (hr : Retry c t c' acts) : Inv c' := by
  obtain ⟨hlt, a, hsend, hp, -, -⟩ := hr
  have hf := send_facts hsend
  refine inv_cons h hw hm hs _ _ hp (fun u hu => (mem_without.1 hu).1) (by simp; omega) ⟨_, hf.1⟩ ?_
  intro code obj hreq
  exact hf.2 code obj hreq

/-- Every step the rules allow keeps the invariant: it holds in every
reachable client state. -/
theorem inv_step {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c ev c' acts) : Inv c' := by
  obtain ⟨-, hw', hmax, hret, hstr, hs⟩ := hs
  cases ev with
  | demand target req op =>
    rcases hs with ⟨-, a, hsend, hp, -, -⟩ | ⟨-, ⟨hp, -⟩, -⟩
    · have hf := send_facts hsend
      exact inv_cons h hw' hret hstr _ _ hp (fun u hu => hu) (Nat.zero_le _) ⟨_, hf.1⟩
        (fun code obj hreq => hf.2 code obj hreq)
    · exact inv_sub h hw' hret hstr (fun u hu => hp ▸ hu)
  | response a =>
    simp only at hstr hs
    split at hs
    · rename_i hrcv
      exact inv_sub h hw' hret (by rw [hstr, hrcv]) (fun u hu => hs.1.1 ▸ hu)
    · rename_i t r hrcv
      obtain ⟨hp, -, -⟩ := hs
      obtain ⟨htm, -, hpos⟩ := receive_spec hrcv
      obtain ⟨hdec, -⟩ := hpos r rfl
      rw [hrcv] at hstr
      refine ⟨hw', fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
      · rw [hret]; rw [hp] at hu; exact h.retries u (mem_without.1 hu).1
      · rw [hp] at hu; exact h.unit u (mem_without.1 hu).1
      · intro u hu code obj hreq
        rw [hp] at hu
        obtain ⟨hu, hne⟩ := mem_without.1 hu
        have hc := h.cont u hu code obj hreq
        by_cases hsp : code = .specific
        · exact Or.inl hsp
        · have key : c'.previousDeviceId u.operation u.target u.req =
              c.previousDeviceId u.operation u.target u.req := by
            simp only [Client.previousDeviceId, hreq, deviceIdStream_devId, hstr]
            rw [remember_other]
            intro dr hr hdsp ⟨hop, htg, hcode⟩
            subst hr
            obtain ⟨o, hto, -⟩ := decodeResponse_devId hdec
            exact h.single t htm u hu (Ne.symm hne) hop.symm htg.symm dr.code o obj hdsp hto
              (hcode ▸ hreq)
          rw [key]; exact hc
      · intro u hu v hv
        rw [hp] at hu hv
        exact h.single u (mem_without.1 hu).1 v (mem_without.1 hv).1
    · rename_i t e hrcv
      obtain ⟨hp, -, -⟩ := hs
      exact inv_sub h hw' hret (by rw [hstr, hrcv]) (fun u hu => by
        rw [hp] at hu; exact (mem_without.1 hu).1)
  | timerExpired tid =>
    simp only at hstr hs
    split at hs
    · exact inv_sub h hw' hret hstr (fun u hu => hs.1.1 ▸ hu)
    · rename_i t hf
      have htm := List.mem_of_find?_eq_some hf
      rcases hs with hr | ⟨-, hp, -, -⟩
      · exact retry_facts h hw' hret hstr hr
      · exact inv_sub h hw' hret hstr (fun u hu => by rw [hp] at hu; exact (mem_without.1 hu).1)
  | sendFailed tid =>
    simp only at hstr hs
    split at hs
    · exact inv_sub h hw' hret hstr (fun u hu => hs.1.1 ▸ hu)
    · obtain ⟨hp, -, -⟩ := hs
      exact inv_sub h hw' hret hstr (fun u hu => by rw [hp] at hu; exact (mem_without.1 hu).1)
  | closeRequest =>
    exact inv_sub h hw' hret hstr (fun u hu => hs.1 ▸ hu)

/-! ## A client -/

/-- The Unit Identifier a client puts in a request for its target: 0xFF for
a server directly on TCP/IP, the serial address behind a gateway ([TCP]
4.4.1.2). -/
def unitFor : UnitTarget → Wire.Byte
  | .direct => 0xFF
  | .gateway sl => Wire.byte sl

/-- The smallest Transaction Identifier below 17 that is not pending. -/
def freshTid (pending : List Txn) : Nat :=
  ((List.range 17).find? (fun n => decide (n ∉ pending.map Txn.tid))).getD 0

theorem freshTid_spec (pending : List Txn) (hl : pending.length ≤ 16) : freshTid pending ∉ pending.map Txn.tid ∧ freshTid pending < 65536 := by
  unfold freshTid
  cases hf : (List.range 17).find? (fun n => decide (n ∉ pending.map Txn.tid)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.1 hf
    have hsub : List.range 17 ⊆ pending.map Txn.tid := by
      intro n hn'
      have := hall n hn'
      simpa using this
    have := (List.nodup_range).subperm hsub |>.length_le
    simp at this
    omega
  | some n =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [Option.getD_some]
    exact ⟨hp, by simp at hm; omega⟩

theorem unitFor_ok {target : UnitTarget} (h : ∃ u, UnitIdOk target u) : UnitIdOk target (unitFor target) := by
  obtain ⟨u, hu⟩ := h
  cases target with
  | direct => exact Or.inl rfl
  | gateway sl =>
    obtain ⟨hs, hv⟩ := hu
    refine ⟨hs, ?_⟩
    have : sl < 256 := by
      rcases hs with ⟨-, h2⟩ | h0
      · omega
      · omega
    show (Wire.byte sl).val = sl
    rw [Wire.byte_val, Nat.mod_eq_of_lt this]

/-- The request the user application asks for is one it can make ([TCP]
4.4.1.2: "The user application that initiates the demand has to provide
all required information which enables the Client to encode the request";
[APP] 6.21 for the Object Id of an identification stream). -/
def DemandOk (c : Client) (target : UnitTarget) (req : Request) (op : Nat) : Prop :=
  req.Valid ∧ (∃ u, UnitIdOk target u) ∧
    ∀ code obj, req = .readDeviceIdentification code obj →
      DevIdContinuation (c.previousDeviceId op target req) code obj ∧
        (code ≠ .specific → ∀ t ∈ c.pending, t.operation = op → t.target = target →
          ∀ other, t.req ≠ .readDeviceIdentification code other)

/-- The client ([TCP] 4.4.1, figures 11 and 12, 4.2.1 rule 2). -/
def act (c : Client) : ClientEvent → Client × List ClientAction
  | .demand target req op =>
      if c.pending.length < c.maxTransactions then
        let a : Adu := ⟨freshTid c.pending, 0, unitFor target, encodeRequest req⟩
        ({ c with pending := ⟨a.transactionId, req, target, 0, op⟩ :: c.pending, connected := true },
          [.send a])
      else (c, [.negative req none .noTransactionAvailable])
  | .response a =>
      match c.receive a with
      | .discard => (c, [])
      | .confirmation t (.positive r) =>
          ({ c with pending := c.without t, deviceIdStreams := c.rememberDeviceId t r }, [.positive t.tid r])
      | .confirmation t (.negative e) =>
          ({ c with pending := c.without t }, [.negative t.req (some t.tid) (.badResponse e)])
  | .timerExpired tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => (c, [])
      | some t =>
        if t.retries < c.maxRetries then
          let a : Adu := ⟨t.tid, 0, unitFor t.target, encodeRequest t.req⟩
          ({ c with pending := ⟨t.tid, t.req, t.target, t.retries + 1, t.operation⟩ :: c.without t,
                    connected := true }, [.send a])
        else ({ c with pending := c.without t }, [.negative t.req (some t.tid) .timeout])
  | .sendFailed tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => (c, [])
      | some t => ({ c with pending := c.without t }, [.negative t.req (some t.tid) .sendError])
  | .closeRequest => ({ c with connected := false }, [.closeConnection])

/-! ## The client's states are well formed -/

theorem pendingOk_filter {pending : List Txn} {m : Nat} (p : Txn → Bool) (h : ClientPendingOk pending m) :
    ClientPendingOk (pending.filter p) m :=
  ⟨h.1.sublist (List.filter_sublist.map _), h.2.1, h.2.2.1,
    Nat.le_trans (List.length_filter_le _ _) h.2.2.2.1,
    fun t ht => h.2.2.2.2 t (List.mem_of_mem_filter ht)⟩

theorem wf_pending {c : Client} (pending : List Txn) (hw : c.WellFormed)
    (hp : ClientPendingOk pending c.maxTransactions) (conn : Bool) :
    ({ c with pending := pending, connected := conn } : Client).WellFormed :=
  ⟨hp, hw.2⟩

theorem wf_without {c : Client} (t : Txn) (hw : c.WellFormed) :
    ({ c with pending := c.without t } : Client).WellFormed :=
  ⟨pendingOk_filter _ hw.1, hw.2⟩

/-- A positive confirmation leaves the client well formed ([APP] 6.21:
the stream it continues starts at object zero). -/
theorem wf_positive {c : Client} {a : Adu} {t : Txn} {r : Response} (h : Inv c)
    (hr : c.receive a = .confirmation t (.positive r)) :
    ({ c with pending := c.without t, deviceIdStreams := c.rememberDeviceId t r } : Client).WellFormed := by
  obtain ⟨htm, -, hpos⟩ := receive_spec hr
  obtain ⟨hdec, hok⟩ := hpos r rfl
  have hw := h.wf
  refine ⟨pendingOk_filter _ hw.1, ?_⟩
  obtain ⟨hkeys, hprops⟩ := hw.2
  show ((c.rememberDeviceId t r).map _).Nodup ∧ ∀ p ∈ c.rememberDeviceId t r, _
  unfold Client.rememberDeviceId
  split
  · rename_i dr
    split
    · exact ⟨hkeys, hprops⟩
    · rename_i hsp
      have hrest_keys : ((c.deviceIdStreams.filter fun p =>
          !(p.operation = t.operation && p.target = t.target && p.previous.code = dr.code)).map
            fun p => (p.operation, p.target, p.previous.code)).Nodup :=
        hkeys.sublist (List.filter_sublist.map _)
      have hrest_props : ∀ p ∈ c.deviceIdStreams.filter (fun p =>
          !(p.operation = t.operation && p.target = t.target && p.previous.code = dr.code)),
          p.previous.code ≠ .specific ∧ p.previous.moreFollows = true ∧ p.receivedIds.Nodup ∧
            0 ∈ p.receivedIds ∧ p.previous.nextObjectId ∉ p.receivedIds :=
        fun p hp => hprops p (List.mem_of_mem_filter hp)
      split
      · rename_i hmore
        have hsok := hok dr rfl hsp
        simp only [DevIdStreamOk, hmore, ↓reduceIte, decide_eq_true_eq] at hsok
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hrest_keys⟩
          intro hm
          obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
          have hk := (List.mem_filter.1 hp).2
          simp only [Prod.mk.injEq] at he
          simp [he.1, he.2.1, he.2.2] at hk
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · refine ⟨hsp, hmore, hsok.1, ?_, hsok.2⟩
            -- the stream holds object zero
            obtain ⟨o, hto, hrest⟩ := decodeResponse_devId hdec
            obtain ⟨hne, hhead⟩ := hrest hsp
            show 0 ∈ c.deviceIdReceived t dr
            unfold Client.deviceIdReceived
            dsimp only
            by_cases h0 : dr.objects.head?.map Prod.fst = some 0
            · simp only [h0, ↓reduceIte, List.nil_append]
              obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
              rw [hx] at h0 ⊢
              simp at h0
              simp [h0]
            · simp only [h0, ↓reduceIte]
              apply List.mem_append_left
              have hho : dr.objects.head?.map Prod.fst = some o := by
                rcases hhead with h1 | ⟨-, h2⟩
                · exact h1
                · exact absurd h2 h0
              have ho0 : o ≠ 0 := by intro e; subst e; exact h0 hho
              have hc := h.cont t htm dr.code o hto
              rcases hc with hc | hc
              · exact absurd hc hsp
              · cases hpd : c.previousDeviceId t.operation t.target t.req with
                | none => rw [hpd] at hc; exact absurd hc ho0
                | some pr =>
                  simp only [Client.previousDeviceId, Option.map_eq_some_iff] at hpd
                  obtain ⟨p, hp', -⟩ := hpd
                  rw [hp']
                  simp only [Option.map_some, Option.getD_some]
                  have hpm : p ∈ c.deviceIdStreams := by
                    rw [hto, deviceIdStream_devId] at hp'
                    exact List.mem_of_find?_eq_some hp'
                  exact (hprops p hpm).2.2.2.1
          · exact hrest_props p hp
      · exact ⟨hrest_keys, hrest_props⟩
  · exact ⟨hkeys, hprops⟩

/-! ## Never stuck: every event has an allowed step -/

theorem mem_without_tid {c : Client} {t : Txn} : t.tid ∉ (c.without t).map Txn.tid := by
  simp [Client.without]

theorem without_length {c : Client} {t : Txn} (ht : t ∈ c.pending) :
    (c.without t).length < c.pending.length := by
  unfold Client.without
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨t, ht, by simp⟩

theorem pendingOk_retries {tid : Nat} {req : Request} {tg : UnitTarget} {r r' op : Nat} {l : List Txn}
    {m : Nat} (h : ClientPendingOk (⟨tid, req, tg, r, op⟩ :: l) m) :
    ClientPendingOk (⟨tid, req, tg, r', op⟩ :: l) m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simpa using h1, h2, h3, by simpa using h4, ?_⟩
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact h5 ⟨tid, req, tg, r, op⟩ (List.mem_cons_self ..)
  · exact h5 t (List.mem_cons_of_mem _ ht)

theorem act_step (c : Client) (ev : ClientEvent) (h : Inv c)
    (hd : ∀ tg rq op, ev = .demand tg rq op → DemandOk c tg rq op) :
    ClientStep c ev (act c ev).1 (act c ev).2 := by
  have hw := h.wf
  obtain ⟨⟨hnd, hm1, hm16, hlen, hall⟩, -⟩ := hw
  cases ev with
  | demand target req op =>
    obtain ⟨hv, hu, hstream⟩ := hd target req op rfl
    by_cases hl : c.pending.length < c.maxTransactions
    · have hf := freshTid_spec c.pending (by omega)
      have hpend : ClientPendingOk (⟨freshTid c.pending, req, target, 0, op⟩ :: c.pending)
          c.maxTransactions := by
        refine ⟨List.nodup_cons.2 ⟨hf.1, hnd⟩, hm1, hm16, by simp; omega, ?_⟩
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨hf.2, decodeRequest_encode _ hv⟩
        · exact hall t ht
      have hsend : ClientSend c.pending c.maxTransactions target req
          ⟨freshTid c.pending, 0, unitFor target, encodeRequest req⟩
          (c.previousDeviceId op target req) op := by
        refine ⟨rfl, hf.2, hf.1, decodeRequest_encode _ hv, unitFor_ok hu, hpend, ?_⟩
        cases req
        case readDeviceIdentification code obj => exact hstream code obj rfl
        all_goals trivial
      simp only [act, hl, ↓reduceIte]
      exact ⟨h.wf, wf_pending _ h.wf hpend true, rfl, rfl, rfl, Or.inl ⟨hl, _, hsend, rfl, rfl, rfl⟩⟩
    · simp only [act, hl, ↓reduceIte]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, Or.inr ⟨by omega, ⟨rfl, rfl⟩, rfl⟩⟩
  | response a =>
    cases hr : c.receive a with
    | discard =>
      simp only [act, hr]
      exact ⟨h.wf, h.wf, rfl, rfl, by simp [hr], by simp [hr]⟩
    | confirmation t cf =>
      cases cf with
      | positive r =>
        simp only [act, hr]
        exact ⟨h.wf, wf_positive h hr, rfl, rfl, by simp [hr], by simp [hr]⟩
      | negative e =>
        simp only [act, hr]
        exact ⟨h.wf, wf_without t h.wf, rfl, rfl, by simp [hr], by simp only [hr]; exact ⟨rfl, rfl, rfl⟩⟩
  | timerExpired tid =>
    cases hf : c.pending.find? (fun t => t.tid = tid) with
    | none =>
      simp only [act, hf]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, by simp [hf]⟩
    | some t =>
      have htm := List.mem_of_find?_eq_some hf
      by_cases hr : t.retries < c.maxRetries
      · have hpend : ClientPendingOk (⟨t.tid, t.req, t.target, t.retries + 1, t.operation⟩ :: c.without t)
            c.maxTransactions := by
          have hl := without_length htm
          refine ⟨List.nodup_cons.2 ⟨mem_without_tid, (pendingOk_filter _ h.wf.1).1⟩, hm1, hm16,
            by simp only [List.length_cons]; omega, ?_⟩
          intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hall t htm
          · exact hall u (mem_without.1 hu).1
        have hsend : ClientSend (c.without t) c.maxTransactions t.target t.req
            ⟨t.tid, 0, unitFor t.target, encodeRequest t.req⟩
            (c.previousDeviceId t.operation t.target t.req) t.operation := by
          refine ⟨rfl, (hall t htm).1, mem_without_tid, (hall t htm).2, unitFor_ok (h.unit t htm),
            pendingOk_retries hpend, ?_⟩
          have hc := h.cont t htm
          have hs := h.single t htm
          generalize hq : t.req = q at hc hs
          cases q
          case readDeviceIdentification code obj =>
            refine ⟨hc code obj rfl, fun hsp u hu hop htg other hreq => ?_⟩
            obtain ⟨hu, hne⟩ := mem_without.1 hu
            exact hs u hu (Ne.symm hne) hop.symm htg.symm code obj other hsp rfl hreq
          all_goals trivial
        simp only [act, hf, hr, ↓reduceIte]
        refine ⟨h.wf, wf_pending _ h.wf hpend true, rfl, rfl, rfl, ?_⟩
        simp only [hf]
        exact Or.inl ⟨hr, _, hsend, rfl, rfl, rfl⟩
      · simp only [act, hf, hr, ↓reduceIte]
        refine ⟨h.wf, wf_without t h.wf, rfl, rfl, rfl, ?_⟩
        simp only [hf]
        exact Or.inr ⟨by omega, rfl, rfl, rfl⟩
  | sendFailed tid =>
    cases hf : c.pending.find? (fun t => t.tid = tid) with
    | none =>
      simp only [act, hf]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, by simp [hf]⟩
    | some t =>
      simp only [act, hf]
      exact ⟨h.wf, wf_without t h.wf, rfl, rfl, rfl, by simp only [hf]; exact ⟨rfl, rfl, rfl⟩⟩
  | closeRequest =>
    exact ⟨h.wf, ⟨h.wf.1, h.wf.2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms act_step

/-! ## The do-nothing client does not meet the rules -/

/-- A demand is answered: the request is sent, or the user application is
told that no transaction is available ([TCP] figure 12). -/
theorem demand_acts {c c' : Client} {tg : UnitTarget} {rq : Request} {op : Nat}
    {acts : List ClientAction} (h : ClientStep c (.demand tg rq op) c' acts) : acts ≠ [] := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  rcases h with ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

theorem receive_discard {c : Client} {a : Adu} (h : c.receive a = .discard) :
    ∀ t ∈ c.pending, t.tid ≠ a.transactionId := by
  intro t ht he
  unfold Client.receive at h
  cases hc : clientReceive c.pending a with
  | discard =>
    unfold clientReceive at hc
    split at hc
    · rename_i hf
      exact absurd hf (by
        intro hn
        have := List.find?_eq_none.1 hn t ht
        simp [he] at this)
    · repeat' split at hc
      all_goals cases hc
  | confirmation t' cf =>
    rw [hc] at h
    split at h
    · dsimp only at h; split_ifs at h
    · cases h

/-- A response to a pending transaction is confirmed ([TCP] 4.4.1.3: "the
response must be parsed in order to send a MODBUS Confirmation to the User
Application (positive or negative confirmation)"). -/
theorem response_acts {c c' : Client} {a : Adu} {acts : List ClientAction}
    (h : ClientStep c (.response a) c' acts) (hp : ∃ t ∈ c.pending, t.tid = a.transactionId) :
    acts ≠ [] := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  simp only at h
  split at h
  · rename_i hr
    obtain ⟨t, ht, he⟩ := hp
    exact absurd he (receive_discard hr t ht)
  · rw [h.2.2]; simp
  · rw [h.2.2]; simp

/-- A response timer of a pending transaction expiring leads to a retry or
a negative confirmation ([TCP] figure 11). -/
theorem timer_acts {c c' : Client} {tid : Nat} {acts : List ClientAction}
    (h : ClientStep c (.timerExpired tid) c' acts) (hp : tid ∈ c.pending.map Txn.tid) :
    acts ≠ [] := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  simp only at h
  split at h
  · rename_i hf
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hp
    have := List.find?_eq_none.1 hf t ht
    simp [he] at this
  · rcases h with ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp

/-! ## Liveness: every pending transaction ends -/

/-- What the pending transactions may still cost: each one has at most
`maxRetries + 1 - retries` more timer expiries ([TCP] figure 11). -/
def budget (c : Client) : Nat := (c.pending.map fun t => c.maxRetries + 1 - t.retries).sum

theorem eq_of_tid {l : List Txn} (hnd : (l.map Txn.tid).Nodup) {t u : Txn} (ht : t ∈ l) (hu : u ∈ l)
    (he : t.tid = u.tid) : t = u :=
  List.inj_on_of_nodup_map hnd ht hu he

theorem sum_without (f : Txn → Nat) : ∀ (l : List Txn) (t : Txn), (l.map Txn.tid).Nodup → t ∈ l →
    (l.map f).sum = f t + ((l.filter fun u => decide (u.tid ≠ t.tid)).map f).sum
  | [], _, _, ht => by cases ht
  | u :: l, t, hnd, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hu', hnd'⟩ := hnd
    by_cases he : u.tid = t.tid
    · have hut : u = t := by
        rcases List.mem_cons.1 ht with rfl | ht
        · rfl
        · exact absurd (he ▸ List.mem_map_of_mem ht) hu'
      subst hut
      have hall : l.filter (fun x => decide (x.tid ≠ u.tid)) = l := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [ne_eq, decide_eq_true_eq]
        intro hxe
        exact hu' (hxe ▸ List.mem_map_of_mem hx)
      have hc : decide (u.tid ≠ u.tid) = false := by simp
      rw [List.filter_cons, hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hall, List.map_cons, List.sum_cons]
    · have ht' : t ∈ l := by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd rfl he
        · exact ht
      have hc : decide (u.tid ≠ t.tid) = true := by simp [he]
      rw [List.map_cons, List.sum_cons, sum_without f l t hnd' ht', List.filter_cons, hc]
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      omega

theorem budget_without {c c' : Client} {t : Txn} (h : Inv c) (ht : t ∈ c.pending)
    (hp : c'.pending = c.without t) (hm : c'.maxRetries = c.maxRetries) :
    budget c' + (c.maxRetries + 1 - t.retries) = budget c := by
  unfold budget
  rw [hp, hm, sum_without _ c.pending t h.wf.1.1 ht, Client.without]
  omega

theorem timer_decreases {c c' : Client} {tid : Nat} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c (.timerExpired tid) c' acts) (hp : tid ∈ c.pending.map Txn.tid) :
    budget c' < budget c := by
  obtain ⟨-, -, -, hret, -, hs⟩ := hs
  simp only at hs
  split at hs
  · rename_i hf
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hp
    have := List.find?_eq_none.1 hf t ht
    simp [he] at this
  · rename_i t hf
    have htm := List.mem_of_find?_eq_some hf
    have hr := h.retries t htm
    rcases hs with ⟨hlt, a, -, hp', -, -⟩ | ⟨-, hp', -, -⟩
    · have hw := budget_without (c' := { c with pending := c.without t }) h htm rfl rfl
      unfold budget at hw ⊢
      rw [hp', hret]
      simp only [List.map_cons, List.sum_cons] at hw ⊢
      omega
    · have := budget_without (c' := c') h htm hp' hret
      omega

theorem step_nonincreasing {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c ev c' acts) (hnd : ∀ tg rq op, ev ≠ .demand tg rq op) : budget c' ≤ budget c := by
  have hs' := hs
  obtain ⟨-, -, -, hret, -, hs⟩ := hs
  cases ev with
  | demand tg rq op => exact absurd rfl (hnd tg rq op)
  | response a =>
    simp only at hs
    split at hs
    · unfold budget; rw [hs.1.1, hret]
    · rename_i t r hr
      have := budget_without h (receive_spec hr).1 hs.1 hret; omega
    · rename_i t e hr
      have := budget_without h (receive_spec hr).1 hs.1 hret; omega
  | timerExpired tid =>
    by_cases hp : tid ∈ c.pending.map Txn.tid
    · exact Nat.le_of_lt (timer_decreases h hs' hp)
    · simp only at hs
      split at hs
      · unfold budget; rw [hs.1.1, hret]
      · rename_i t hf
        exact absurd (List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hf, by
          simpa using List.find?_some hf⟩) hp
  | sendFailed tid =>
    simp only at hs
    split at hs
    · unfold budget; rw [hs.1.1, hret]
    · rename_i t hf
      have := budget_without h (List.mem_of_find?_eq_some hf) hs.1 hret; omega
  | closeRequest => unfold budget; rw [hs.1, hret]

theorem budget_zero {c : Client} (h : Inv c) (hb : budget c = 0) : c.pending = [] := by
  cases hp : c.pending with
  | nil => rfl
  | cons t l =>
    have hr := h.retries t (by rw [hp]; exact List.mem_cons_self ..)
    unfold budget at hb
    rw [hp] at hb
    simp only [List.map_cons, List.sum_cons] at hb
    omega

/-- A timer fires for a pending transaction ([TCP] figure 11
"Waiting_response_timer_expires"). -/
def TimerHit (c : Client) (ev : ClientEvent) : Prop :=
  ∃ tid, ev = .timerExpired tid ∧ tid ∈ c.pending.map Txn.tid

/-- Every run of the client rules without new demands, in which a response
timer fires whenever a transaction is pending, reaches a state with no
pending transaction ([APP] 7: "The client program will eventually process
a timeout condition for the request"; [TCP] 4.4.1.1, figure 11). -/
theorem drains (f : ℕ → Client) (ev : ℕ → ClientEvent) (acts : ℕ → List ClientAction)
    (h0 : Inv (f 0)) (hstep : ∀ n, ClientStep (f n) (ev n) (f (n + 1)) (acts n))
    (hnd : ∀ n tg rq op, ev n ≠ .demand tg rq op)
    (hfair : ∀ n, (f n).pending ≠ [] → ∃ m, n ≤ m ∧ TimerHit (f m) (ev m)) :
    ∃ n, (f n).pending = [] := by
  have hinv : ∀ n, Inv (f n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact inv_step ih (hstep n)
  have hmono : ∀ n k, budget (f (n + k)) ≤ budget (f n) := by
    intro n k
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact Nat.le_trans (step_nonincreasing (hinv _) (hstep _) (hnd _)) ih
  by_contra hne
  have hall : ∀ n, (f n).pending ≠ [] := fun n he => hne ⟨n, he⟩
  have hk : ∀ k, ∃ n, budget (f n) + k ≤ budget (f 0) := by
    intro k
    induction k with
    | zero => exact ⟨0, by omega⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hnm, tid, hev, hp⟩ := hfair n (hall n)
      have hdec : budget (f (m + 1)) < budget (f m) := by
        have := hstep m
        rw [hev] at this
        exact timer_decreases (hinv m) this hp
      have hmn : budget (f m) ≤ budget (f n) := by
        have := hmono n (m - n)
        rwa [Nat.add_sub_cancel' hnm] at this
      exact ⟨m + 1, by omega⟩
  obtain ⟨n, hn⟩ := hk (budget (f 0) + 1)
  omega

/-- Every pending transaction stays pending, is confirmed positively or
negatively by the step, or is retried ([TCP] 4.4.1.3, figure 11). -/
theorem step_confirms {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} {t : Txn}
    (h : Inv c) (hs : ClientStep c ev c' acts) (ht : t ∈ c.pending) :
    t ∈ c'.pending ∨ (∃ r, ClientAction.positive t.tid r ∈ acts) ∨
      (∃ why, ClientAction.negative t.req (some t.tid) why ∈ acts) ∨
      (∃ t' ∈ c'.pending, t'.req = t.req ∧ t'.target = t.target ∧ t'.operation = t.operation ∧
        t'.retries = t.retries + 1 ∧ ∃ a, acts = [.send a]) := by
  have hnd := h.wf.1.1
  obtain ⟨-, -, -, -, -, hs⟩ := hs
  -- a transaction other than the one the step ends is still pending
  have keep : ∀ t0 ∈ c.pending, c'.pending = c.without t0 → t.tid ≠ t0.tid → t ∈ c'.pending :=
    fun t0 _ hp hne => by rw [hp]; exact mem_without.2 ⟨ht, hne⟩
  cases ev with
  | demand tg rq op =>
    rcases hs with ⟨_, _, _, hp, _, _⟩ | ⟨_, ⟨hp, _⟩, _⟩
    · exact Or.inl (by rw [hp]; exact List.mem_cons_of_mem _ ht)
    · exact Or.inl (hp ▸ ht)
  | response a =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 r hr
      have h0 := (receive_spec hr).1
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hs.2.2]; exact Or.inr (Or.inl ⟨r, by simp⟩)
      · exact Or.inl (keep t0 h0 hs.1 he)
    · rename_i t0 e hr
      have h0 := (receive_spec hr).1
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hs.2.2]; exact Or.inr (Or.inr (Or.inl ⟨.badResponse e, by simp⟩))
      · exact Or.inl (keep t0 h0 hs.1 he)
  | timerExpired tid =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 hf
      have h0 := List.mem_of_find?_eq_some hf
      rcases hs with ⟨_, a, _, hp, _, hacts⟩ | ⟨_, hp, _, hacts⟩
      · by_cases he : t.tid = t0.tid
        · rw [eq_of_tid hnd ht h0 he]
          exact Or.inr (Or.inr (Or.inr ⟨⟨a.transactionId, t0.req, t0.target, t0.retries + 1, t0.operation⟩,
            by rw [hp]; exact List.mem_cons_self .., rfl, rfl, rfl, rfl, a, hacts⟩))
        · exact Or.inl (by rw [hp]; exact List.mem_cons_of_mem _ (mem_without.2 ⟨ht, he⟩))
      · by_cases he : t.tid = t0.tid
        · rw [eq_of_tid hnd ht h0 he, hacts]; exact Or.inr (Or.inr (Or.inl ⟨.timeout, by simp⟩))
        · exact Or.inl (keep t0 h0 hp he)
  | sendFailed tid =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 hf
      have h0 := List.mem_of_find?_eq_some hf
      obtain ⟨hp, -, hacts⟩ := hs
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hacts]; exact Or.inr (Or.inr (Or.inl ⟨.sendError, by simp⟩))
      · exact Or.inl (keep t0 h0 hp he)
  | closeRequest => exact Or.inl (hs.1 ▸ ht)

#print axioms drains
#print axioms step_confirms

/-! ## A run that meets the premises of `drains` -/

/-- A client with one Read Holding Registers request pending and one retry
allowed. -/
def waitingClient : Client :=
  { maxTransactions := 1, maxRetries := 1, connected := true, deviceIdStreams := [],
    pending := [⟨1, .readHoldingRegisters 0 1, .direct, 0, 0⟩] }

/-- The client's states while the response timer keeps expiring and no
response arrives. -/
def lossyRun : ℕ → Client
  | 0 => waitingClient
  | n + 1 => (act (lossyRun n) (.timerExpired 1)).1

theorem waitingClient_inv : Inv waitingClient := by
  have hv : (Request.readHoldingRegisters 0 1).Valid :=
    ⟨by simp [Request.FieldsValid], by decide⟩
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, ?_⟩, by simp [waitingClient]⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [waitingClient, List.mem_singleton] at ht
    subst ht
    exact ⟨by decide, decodeRequest_encode _ hv⟩
  · intro t ht; simp only [waitingClient, List.mem_singleton] at ht; subst ht; decide
  · intro t ht; simp only [waitingClient, List.mem_singleton] at ht; subst ht; exact ⟨0xFF, Or.inl rfl⟩
  · intro t ht code obj hr; simp only [waitingClient, List.mem_singleton] at ht; subst ht; cases hr
  · intro t ht u hu; simp only [waitingClient, List.mem_singleton] at ht hu; subst ht; subst hu
    intro hne; exact absurd rfl hne

theorem lossyRun_inv : ∀ n, Inv (lossyRun n)
  | 0 => waitingClient_inv
  | n + 1 => inv_step (lossyRun_inv n) (act_step _ _ (lossyRun_inv n) (fun _ _ _ h => nomatch h))

theorem lossyRun_late : ∀ n, (lossyRun (n + 2)).pending = []
  | 0 => rfl
  | n + 1 => by
    show (act (lossyRun (n + 2)) (.timerExpired 1)).1.pending = []
    have h := lossyRun_late n
    unfold act
    rw [h]
    exact h

/-- The premises of `drains` can hold: in this run every step is one the
rules allow, no demand arrives, and the response timer fires whenever a
transaction is pending. The run starts with a pending transaction, retries
it once and then confirms it negatively. -/
theorem drains_example :
    Inv (lossyRun 0) ∧
      (∀ n, ClientStep (lossyRun n) (.timerExpired 1) (lossyRun (n + 1))
        (act (lossyRun n) (.timerExpired 1)).2) ∧
      (∀ n, (lossyRun n).pending ≠ [] → ∃ m, n ≤ m ∧ TimerHit (lossyRun m) (.timerExpired 1)) ∧
      (lossyRun 0).pending ≠ [] ∧ (lossyRun 1).pending ≠ [] ∧
      (act (lossyRun 0) (.timerExpired 1)).2 =
        [.send ⟨1, 0, 0xFF, encodeRequest (.readHoldingRegisters 0 1)⟩] ∧
      (act (lossyRun 1) (.timerExpired 1)).2 =
        [.negative (.readHoldingRegisters 0 1) (some 1) .timeout] := by
  refine ⟨waitingClient_inv, fun n => act_step _ _ (lossyRun_inv n) (fun _ _ _ h => nomatch h),
    ?_, by decide, by decide, rfl, rfl⟩
  intro n hn
  match n, hn with
  | 0, _ => exact ⟨0, le_refl _, 1, rfl, by decide⟩
  | 1, _ => exact ⟨1, le_refl _, 1, rfl, by decide⟩
  | k + 2, hn => exact absurd (lossyRun_late k) hn

#print axioms drains_example

end Modbus.ClientWitness
