import DnsEngineRust.Step
import DnsEngineRust.View

/-! # The closing shape over the inputs the Rust has (brief step 3, items 2 and 3)

The top theorem is `DnsEngine.Interface.Obligations`, whose `start` and
`refines` fields speak of an `Interface.Engine`. This file builds that
engine from the translated `Dns::new` and `Dns::step` (`rustEngine`) and
proves both fields for the inputs the Rust has, under the owner's decision
1: machine limits as an explicit hypothesis on the run.

* `Covered`: the thirteen spec inputs with a Rust input (`lookup`,
  `partialRead`, `established`, `closed`, `connectFailed`,
  `abortConnection`, `serverIdlePolicy`, `entropy`, `drain`, `tick`,
  `reduceUdp`, `malformed`, `answer`). `message` and `replaceZones` are
  not covered yet. The result is partial until `Covered` is removed.
* `InputFits`: the machine limits. Handles, keys, deadlines and times
  below 2^64; at most `S` servers; addresses of 4 or 16 octets; a tick
  that keeps the clock below `clockLimit` = 2^62 ms (about 146 million
  years). Any lookup name fits.
* `normName`: a lookup carries an invalid name into the engine as
  `badName`, the one invalid name the Rust wire form reads back. The spec
  never shows an invalid name (`badLookup` queues the handle alone), so
  `transition_normLookup` carries the spec's step on the normalized lookup
  back to the original lookup (Astra DNS-H1).
* `encode` and `encode_view`: every covered input that fits is, with its
  lookup name normalized (`normInput`), the view of a Rust input.
* `rustEngine`: the `Interface.Engine`. A step outside `Covered` and
  `InputFits` leaves the engine unchanged (the engine never sees it).
* `Fits`: what the engine needs of the configuration (`Agrees`, `Accepts`).
* `Runs`: the engine states reached from the start through inputs the
  layers below can supply (`InputBelow`) that are covered and fit.
* `rust_start` (`Obligations.start`) and `rust_refines`
  (`Obligations.refines` over `Runs`, `Covered` and `InputFits`).
* `default_fits`: the spec's default configuration fits an engine with
  the spec's default budgets (`maxLookups` 256, `workLimit` 128,
  `maxRetained` 65536), so `Fits` is not empty. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

/-! ## Machine numbers from the spec's -/

def natU8 (x : Nat) : U8 := U8.ofNatCore (x % 2^8) (Nat.mod_lt _ (by decide))
def natU16 (x : Nat) : U16 := U16.ofNatCore (x % 2^16) (Nat.mod_lt _ (by decide))
def natU64 (x : Nat) : U64 := U64.ofNatCore (x % 2^64) (Nat.mod_lt _ (by decide))
def natUsize (x : Nat) : Usize :=
  Usize.ofNatCore (x % 2^UScalarTy.Usize.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem natU8_val (x : Nat) : (natU8 x).val = x % 2^8 := U8.ofNatCore_val_eq _
theorem natU16_val (x : Nat) : (natU16 x).val = x % 2^16 := U16.ofNatCore_val_eq _
theorem natU64_val (x : Nat) : (natU64 x).val = x % 2^64 := U64.ofNatCore_val_eq _
theorem natUsize_val (x : Nat) : (natUsize x).val = x % 2^UScalarTy.Usize.numBits :=
  Usize.ofNatCore_val_eq _

theorem natU64_val_of_lt {x : Nat} (h : x < 2^64) : (natU64 x).val = x := by
  rw [natU64_val, Nat.mod_eq_of_lt h]

theorem natUsize_val_of_le {x : Nat} {n : Usize} (h : x ≤ n.val) : (natUsize x).val = x := by
  rw [natUsize_val, Nat.mod_eq_of_lt]
  have := n.hBounds
  omega

theorem fin16_natU16 (p : Fin (2^16)) : fin16 (natU16 p.val) = p := by
  apply Fin.ext
  simp only [fin16, natU16_val, Nat.mod_eq_of_lt p.isLt]

def toU8 (b : UInt8) : U8 := natU8 b.toNat

theorem octet_toU8 (b : UInt8) : octet (toU8 b) = b := by
  apply UInt8.toNat_inj.mp
  simp only [octet, toU8, UInt8.toNat_ofNatLT, natU8_val]
  exact Nat.mod_eq_of_lt b.toNat_lt

theorem map_octet_toU8 (xs : List UInt8) : (xs.map toU8).map octet = xs := by
  simp only [List.map_map]
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left (fun b _ => octet_toU8 b)

/-- The octets as a slice. -/
def sliceOf (b : Dns.Bytes) (h : b.length ≤ 65535) : Slice U8 :=
  Slice.from (b.map toU8) (by
    have : (65535 : Nat) ≤ Usize.max := by scalar_tac
    simp only [List.length_map]
    omega)

theorem octetsView_sliceOf (b : Dns.Bytes) (h : b.length ≤ 65535) :
    octetsView (sliceOf b h) = b := by
  simp only [octetsView, sliceOf, Slice.from_val, List.map_map]
  conv => rhs; rw [← List.map_id b]
  apply List.map_congr_left
  intro x _
  have := octet_toU8 x
  simp only [octet] at this
  simp only [Function.comp, id]
  apply UInt8.toNat_inj.mp
  have h2 := congrArg UInt8.toNat this
  simp only [UInt8.toNat_ofNatLT] at h2
  simp only [h2]
  exact Nat.mod_eq_of_lt x.toNat_lt

/-! ## Fixed-size storage -/

/-- `l` padded with zeros, or cut, to `n` items. -/
def pad {α : Type} (z : α) (n : Nat) (l : List α) : List α := (l ++ List.replicate n z).take n

theorem pad_length {α : Type} (z : α) (n : Nat) (l : List α) : (pad z n l).length = n := by
  simp only [pad, List.length_take, List.length_append, List.length_replicate]
  omega

theorem pad_take {α : Type} {z : α} {n k : Nat} {l : List α} (hk : l.length = k) (hkn : k ≤ n) :
    (pad z n l).take k = l := by
  rw [pad, List.take_take, Nat.min_eq_left hkn, ← hk]
  exact List.take_left' rfl

/-! ## Endpoints -/

/-- The address lengths the Rust endpoint holds (IPv4 or IPv6). -/
def EpFits (e : Dns.Endpoint) : Prop := e.addr.length = 4 ∨ e.addr.length = 16

def encodeEp (e : Dns.Endpoint) : Endpoint :=
  { addr := Array.from (pad 0#u8 16 (e.addr.map toU8)) (by rw [pad_length]; rfl)
    wide := decide (e.addr.length = 16)
    port := natU16 e.port.val }

theorem epView_encode {e : Dns.Endpoint} (h : EpFits e) : epView (encodeEp e) = e := by
  have hw : width (decide (e.addr.length = 16)) = e.addr.length := by
    rcases h with h | h <;> simp [width, h]
  have haddr : addrView (encodeEp e) = e.addr := by
    simp only [addrView, encodeEp, Array.from_val, hw]
    rw [pad_take (by simp) (by rcases h with h | h <;> omega), map_octet_toU8]
  have hport : fin16 (encodeEp e).port = e.port := fin16_natU16 e.port
  simp only [epView]
  rw [haddr, hport]

/-! ## Names -/

/-- A name's wire form: each label after its length octet, then the root. -/
def nameWire : Dns.Name → List U8
  | [] => [0#u8]
  | l :: ls => natU8 l.length :: (l.map toU8 ++ nameWire ls)

theorem nameWire_length (n : Dns.Name) : (nameWire n).length = Dns.Name.wireLength n := by
  induction n with
  | nil => rfl
  | cons l ls ih =>
    simp only [nameWire, List.length_cons, List.length_append, List.length_map, ih,
      Dns.Name.wireLength, List.foldr_cons]
    omega

theorem length_lt_wireLength (n : Dns.Name) : n.length < Dns.Name.wireLength n := by
  induction n with
  | nil => simp [Dns.Name.wireLength]
  | cons l ls ih =>
    simp only [Dns.Name.wireLength, List.foldr_cons, List.length_cons] at ih ⊢
    omega

theorem labels_nameWire : ∀ (n : Dns.Name) (fuel : Nat), (∀ l ∈ n, Dns.Label.Valid l) →
    n.length < fuel → labels fuel (nameWire n) = n
  | [], fuel, _, hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [labels, nameWire]
  | l :: ls, fuel, hv, hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hl := hv l (List.mem_cons_self ..)
    have hlen : (natU8 l.length).val = l.length := by
      rw [natU8_val, Nat.mod_eq_of_lt (by have := hl.2; omega)]
    have h0 : ¬ (natU8 l.length).val = 0 := by rw [hlen]; have := hl.1; omega
    have h63 : ¬ 63 < (natU8 l.length).val := by rw [hlen]; have := hl.2; omega
    have hrest : ¬ (l.map toU8 ++ nameWire ls).length < l.length := by simp
    have h0' : ¬ l.length = 0 := by rw [← hlen]; exact h0
    have h63' : ¬ 63 < l.length := by rw [← hlen]; exact h63
    have ih := labels_nameWire ls k (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (by simp at hf; omega)
    simp only [nameWire, labels, hlen, h0', h63', hrest, ↓reduceIte]
    rw [List.take_left' (by simp), List.drop_left' (by simp), map_octet_toU8, ih]

/-- The lookup names the Rust wire form carries exactly: every valid name,
and `badName`, the one invalid name every malformed wire form reads as. -/
def NameFits (n : Dns.Name) : Prop := Dns.Name.Valid n ∨ n = badName

theorem nameWire_badName : labels 256 (nameWire badName) = badName := by
  have h : (natU8 (List.replicate 64 (0 : UInt8)).length).val = 64 := by
    simp [natU8_val]
  simp only [badName, nameWire, labels, h]
  simp

theorem nameWire_le {n : Dns.Name} (h : NameFits n) : (nameWire n).length ≤ 255 := by
  rcases h with h | rfl
  · rw [nameWire_length]; exact h.2
  · simp [badName, nameWire]

def encodeName (n : Dns.Name) : names.Name :=
  { len := natU8 (nameWire n).length
    wire := Array.from (pad 0#u8 255 (nameWire n)) (by rw [pad_length]; rfl) }

theorem nameView_encode {n : Dns.Name} (h : NameFits n) : nameView (encodeName n) = n := by
  have hle := nameWire_le h
  have hlen : (natU8 (nameWire n).length).val = (nameWire n).length := by
    rw [natU8_val, Nat.mod_eq_of_lt (by omega)]
  simp only [nameView, encodeName, Array.from_val, hlen]
  rw [pad_take rfl hle]
  rcases h with h | rfl
  · exact labels_nameWire n 256 h.1 (by have := length_lt_wireLength n; have := h.2; omega)
  · exact nameWire_badName

def encodeQuestion (q : Dns.Question) : Question :=
  ⟨encodeName q.qname, natU16 q.qtype.val, natU16 q.qclass.val⟩

theorem questionView_encode {q : Dns.Question} (h : NameFits q.qname) :
    questionView (encodeQuestion q) = q := by
  cases q
  simp only [questionView, encodeQuestion, nameView_encode h, fin16_natU16]

/-! ## Invalid names

The spec never shows a lookup's name when the name is invalid: `badLookup`
queues a result with the handle alone, and `duplicateHandle` and
`busyLookup` read only the handle. So every invalid name behaves as
`badName`, the one invalid name the Rust wire form carries (Astra DNS-H1).
A lookup carries its name into the engine as `normName`, and the spec's
transition on the normalized lookup is a transition on the original one
(`transition_normLookup`). -/

open Classical in
/-- The name a lookup carries into the engine: itself when valid, and
`badName` otherwise. -/
noncomputable def normName (n : Dns.Name) : Dns.Name := if Dns.Name.Valid n then n else badName

theorem normName_fits (n : Dns.Name) : NameFits (normName n) := by
  unfold normName
  split
  · exact Or.inl ‹_›
  · exact Or.inr rfl

/-- A lookup with its name as the engine holds it. -/
noncomputable def normLookup (l : DnsEngine.Lookup) : DnsEngine.Lookup :=
  { l with question := { l.question with qname := normName l.question.qname } }

theorem normLookup_of_valid {l : DnsEngine.Lookup} (h : Dns.Name.Valid l.question.qname) :
    normLookup l = l := by
  unfold normLookup normName
  simp only [h, ite_true]

theorem badName_not_valid : ¬ Dns.Name.Valid badName := fun h => badName_invalid h.1

/-- The spec's step on the normalized lookup is a step on the lookup. -/
theorem transition_normLookup {cfg : DnsEngine.Config} {s s' : DnsEngine.State}
    {l : DnsEngine.Lookup} {o : Option DnsEngine.Output}
    (h : DnsEngine.Transition cfg s (.lookup (normLookup l)) o s') :
    DnsEngine.Transition cfg s (.lookup l) o s' := by
  by_cases hv : Dns.Name.Valid l.question.qname
  · rwa [normLookup_of_valid hv] at h
  · have hbad : ¬ Dns.Name.Valid (normLookup l).question.qname := by
      simp only [normLookup, normName, hv, ite_false]
      exact badName_not_valid
    have hnl : ¬ DnsEngine.Lookup.Valid s l := fun hl => hv hl.1
    cases h with
    | lookup _ hl _ _ => exact absurd hl.1 hbad
    | expiredLookup _ hl _ _ => exact absurd hl.1 hbad
    | badLookup _ _ hd hroom => exact .badLookup s l hnl hd hroom
    | duplicateHandle _ hd => exact .duplicateHandle s l hd
    | busyLookup _ hd hroom => exact .busyLookup s l hd hroom

/-! ## Lookups and connections -/

def encodeEdns : DnsEngine.EdnsMode → EdnsMode
  | .off => .Off
  | .optional => .Optional
  | .required => .Required

theorem ednsView_encode (m : DnsEngine.EdnsMode) : ednsView (encodeEdns m) = m := by
  cases m <;> rfl

/-- What a lookup needs to be a Rust `Lookup S`. Any name fits: an invalid
one is carried as `badName`. -/
def LookupFits (S : Nat) (l : DnsEngine.Lookup) : Prop :=
  l.handle < 2^64 ∧ l.deadline < 2^64 ∧ l.servers.length ≤ S ∧ (∀ e ∈ l.servers, EpFits e)

noncomputable def encodeLookup (S : Usize) (l : DnsEngine.Lookup) : Lookup S :=
  { handle := natU64 l.handle
    question := encodeQuestion { l.question with qname := normName l.question.qname }
    servers := Array.from (pad (encodeEp ⟨[], 0⟩) S.val (l.servers.map encodeEp)) (pad_length _ _ _)
    server_count := natUsize l.servers.length
    deadline := natU64 l.deadline
    tcp_first := l.tcpFirst
    edns := encodeEdns l.edns }

theorem lookupView_encode {S : Usize} {l : DnsEngine.Lookup} (h : LookupFits S.val l) :
    lookupView (encodeLookup S l) = normLookup l := by
  obtain ⟨hh, hd, hn, he⟩ := h
  have hq := normName_fits l.question.qname
  have hs : ((pad (encodeEp ⟨[], 0⟩) S.val (l.servers.map encodeEp)).take
      (natUsize l.servers.length).val).map epView = l.servers := by
    rw [natUsize_val_of_le hn, pad_take (by simp) hn, List.map_map]
    conv => rhs; rw [← List.map_id l.servers]
    exact List.map_congr_left (fun e he' => epView_encode (he e he'))
  cases l
  simp only [lookupView, encodeLookup, normLookup, Array.from_val] at hs hq ⊢
  rw [hs, natU64_val_of_lt hh, natU64_val_of_lt hd, questionView_encode hq, ednsView_encode]

/-- What a connection needs to be a Rust `Connection`. -/
def ConnFits (c : DnsEngine.Connection) : Prop :=
  c.key < 2^64 ∧ c.activity < 2^64 ∧ EpFits c.localEndpoint ∧ EpFits c.remote ∧
    c.negotiatedIdle = none

def encodeConn (c : DnsEngine.Connection) : Connection :=
  { key := natU64 c.key, «local» := encodeEp c.localEndpoint, remote := encodeEp c.remote,
    client := c.client, activity := natU64 c.activity }

theorem connView_encode {c : DnsEngine.Connection} (h : ConnFits c) : connView (encodeConn c) = c := by
  obtain ⟨hk, ha, hl, hr, hi⟩ := h
  cases c
  simp only at hi
  subst hi
  simp only [connView, encodeConn, natU64_val_of_lt hk, natU64_val_of_lt ha, epView_encode hl,
    epView_encode hr]

/-! ## Routes and malformed messages -/

/-- What a route needs to be a Rust `Route`. -/
def RouteFits : DnsEngine.Route → Prop
  | .udp l r => EpFits l ∧ EpFits r
  | .tcp k => k < 2^64

def encodeRoute : DnsEngine.Route → Route
  | .udp l r => .Udp (encodeEp l) (encodeEp r)
  | .tcp k => .Tcp (natU64 k)

theorem routeView_encode {r : DnsEngine.Route} (h : RouteFits r) : routeView (encodeRoute r) = r := by
  cases r with
  | udp l rm => simp only [encodeRoute, routeView, epView_encode h.1, epView_encode h.2]
  | tcp k => simp only [encodeRoute, routeView, natU64_val_of_lt (show k < 2^64 from h)]

open Classical in
/-- The octets a recovered failure came from (`MalformedBelow`), as the
slice the engine holds; empty for a failure no octets give. -/
noncomputable def failureOctets (f : DnsEngine.DecodeFailure) : Slice U8 :=
  if h : DnsEngine.Interface.MalformedBelow f then sliceOf (Classical.choose h) (Classical.choose_spec h).1
  else sliceOf [] (by simp)

/-- A failure the codec recovered from at most 65,535 octets is the view of
those octets with its OPT finding. -/
theorem failView_encode {f : DnsEngine.DecodeFailure} (h : DnsEngine.Interface.MalformedBelow f) :
    failView (failureOctets f) f.optPresent = f := by
  have hspec := Classical.choose_spec h
  obtain ⟨hlen, -, hhead, hq, -, -, hopt⟩ := hspec
  have hb : bytesOf (failureOctets f) = Classical.choose h := by
    rw [bytesOf_eq (s := failureOctets f) rfl]
    simp only [failureOctets, h, ↓reduceDIte]
    exact octetsView_sliceOf _ _
  simp only [failView, hb]
  rw [← hhead, ← hq, ← hopt]

/-! ## Inputs -/

/-- The spec inputs with a Rust input. `message` and `replaceZones` have
none yet (brief steps 4 and 5); the closing theorems are partial until
this predicate is removed. -/
def Covered : DnsEngine.Input → Prop
  | .lookup _ | .partialRead _ | .established _ | .closed _ | .connectFailed _ _
  | .abortConnection _ | .serverIdlePolicy _ | .entropy _ _ | .drain | .tick _ | .reduceUdp _ _
  | .malformed _ _ | .answer _ => True
  | .message _ _ _ | .replaceZones _ => False

/-- The machine limits on a covered input at state `s` (owner decision 1):
numbers below 2^64, at most `S` servers, IPv4 or IPv6 addresses, a tick
that keeps the clock below `clockLimit` (2^62 ms), and a malformed message
of at most 65,535 octets (`MalformedBelow`, which `InputBelow` also
supplies). Any lookup name fits (`normName`). The two inputs without Rust
state their limits when their Rust input lands; `Covered` excludes them
until then. -/
def InputFits (S : Nat) (s : DnsEngine.State) : DnsEngine.Input → Prop
  | .lookup l => LookupFits S l
  | .partialRead k => k < 2^64
  | .established c => ConnFits c
  | .closed k => k < 2^64
  | .connectFailed l r => EpFits l ∧ EpFits r
  | .abortConnection k => k < 2^64
  | .serverIdlePolicy ms => ms < 2^64
  | .entropy _ _ => True
  | .drain => True
  | .tick elapsed => s.now + elapsed < clockLimit
  | .reduceUdp handle _ => handle < 2^64
  | .malformed r f => RouteFits r ∧ DnsEngine.Interface.MalformedBelow f
  | .answer handle => handle < 2^64
  | .message _ _ _ | .replaceZones _ => True

/-- The Rust input for a covered spec input. A received message's octets
are held as a slice (`sliceOctets`). -/
noncomputable def encode (S : Usize) : (i : DnsEngine.Input) → Covered i → Input (Slice U8) S
  | .lookup l, _ => .Lookup (encodeLookup S l)
  | .partialRead k, _ => .PartialRead (natU64 k)
  | .established c, _ => .Established (encodeConn c)
  | .closed k, _ => .Closed (natU64 k)
  | .connectFailed l r, _ => .ConnectFailed (encodeEp l) (encodeEp r)
  | .abortConnection k, _ => .AbortConnection (natU64 k)
  | .serverIdlePolicy ms, _ => .ServerIdlePolicy (natU64 ms)
  | .entropy id port, _ => .Entropy (natU16 id.val) (natU16 port.val)
  | .drain, _ => .Drain
  | .tick elapsed, _ => .Tick (natU64 elapsed)
  | .reduceUdp handle size, _ => .ReduceUdp (natU64 handle) (natU16 size.val)
  | .malformed r f, _ => .Malformed (encodeRoute r) (failureOctets f) f.optPresent
  | .answer handle, _ => .Answer (natU64 handle)
  | .message _ _ _, h => h.elim
  | .replaceZones _, h => h.elim

/-- The input as the engine receives it: a lookup's name normalized. -/
noncomputable def normInput : DnsEngine.Input → DnsEngine.Input
  | .lookup l => .lookup (normLookup l)
  | i => i

theorem transition_normInput {cfg : DnsEngine.Config} {s s' : DnsEngine.State}
    {o : Option DnsEngine.Output} :
    ∀ {i : DnsEngine.Input}, DnsEngine.Transition cfg s (normInput i) o s' →
      DnsEngine.Transition cfg s i o s'
  | .lookup _, h => transition_normLookup h
  | .partialRead _, h | .established _, h | .closed _, h | .connectFailed _ _, h
  | .abortConnection _, h | .serverIdlePolicy _, h | .entropy _ _, h | .drain, h | .tick _, h
  | .reduceUdp _ _, h | .message _ _ _, h | .malformed _ _, h | .answer _, h
  | .replaceZones _, h => h

theorem inputBelow_normInput {cfg : DnsEngine.Config} {s : DnsEngine.State} :
    ∀ {i : DnsEngine.Input}, DnsEngine.Interface.InputBelow cfg s i →
      DnsEngine.Interface.InputBelow cfg s (normInput i)
  | .lookup _, _ => trivial
  | .partialRead _, h | .established _, h | .closed _, h | .connectFailed _ _, h
  | .abortConnection _, h | .serverIdlePolicy _, h | .entropy _ _, h | .drain, h | .tick _, h
  | .reduceUdp _ _, h | .message _ _ _, h | .malformed _ _, h | .answer _, h
  | .replaceZones _, h => h

theorem encode_view {S : Usize} {s : DnsEngine.State} :
    ∀ (i : DnsEngine.Input) (hc : Covered i), InputFits S.val s i →
      inputView (encode S i hc) = normInput i
  | .lookup l, _, h => by simp only [encode, inputView, normInput, lookupView_encode h, normInput]
  | .partialRead k, _, h => by simp only [encode, inputView, normInput, natU64_val_of_lt h]
  | .established c, _, h => by simp only [encode, inputView, normInput, connView_encode h]
  | .closed k, _, h => by simp only [encode, inputView, normInput, natU64_val_of_lt h]
  | .connectFailed l r, _, h => by simp only [encode, inputView, normInput, epView_encode h.1, epView_encode h.2]
  | .abortConnection k, _, h => by simp only [encode, inputView, normInput, natU64_val_of_lt h]
  | .serverIdlePolicy ms, _, h => by simp only [encode, inputView, normInput, natU64_val_of_lt h]
  | .entropy id port, _, _ => by simp only [encode, inputView, normInput, fin16_natU16]
  | .drain, _, _ => rfl
  | .tick elapsed, _, h => by
    have : elapsed < 2^64 := by simp only [InputFits, clockLimit] at h; omega
    simp only [encode, inputView, normInput, natU64_val_of_lt this]
  | .reduceUdp handle size, _, h => by simp only [encode, inputView, normInput, natU64_val_of_lt h, fin16_natU16]
  | .malformed r f, _, h => by
    simp only [encode, inputView, normInput, routeView_encode h.1, failView_encode h.2]
  | .answer handle, _, h => by simp only [encode, inputView, normInput, natU64_val_of_lt h]
  | .message _ _ _, hc, _ => hc.elim
  | .replaceZones _, hc, _ => hc.elim

/-- A slice hands its octets over, so every encoded input meets `OctetsOk`. -/
theorem encode_octetsOk {S : Usize} : ∀ (i : DnsEngine.Input) (hc : Covered i),
    OctetsOk (encode S i hc)
  | .malformed _ _, _ => ⟨_, rfl⟩
  | .lookup _, _ | .partialRead _, _ | .established _, _ | .closed _, _ | .connectFailed _ _, _
  | .abortConnection _, _ | .serverIdlePolicy _, _ | .entropy _ _, _ | .drain, _ | .tick _, _
  | .reduceUdp _ _, _ | .answer _, _ => trivial
  | .message _ _ _, hc | .replaceZones _, hc => hc.elim

theorem clockFits_of_inputFits {S : Nat} {s : DnsEngine.State} :
    ∀ {i : DnsEngine.Input}, InputFits S s i → ClockFits s i
  | .tick _, h => h
  | .lookup _, _ | .partialRead _, _ | .established _, _ | .closed _, _ | .connectFailed _ _, _
  | .abortConnection _, _ | .serverIdlePolicy _, _ | .entropy _ _, _ | .drain, _ | .reduceUdp _ _, _
  | .message _ _ _, _ | .malformed _ _, _ | .answer _, _ | .replaceZones _, _ => trivial

/-! ## The engine -/

variable {L S A C Q P X : Usize}

/-- The engine `rustEngine` runs: received octets held as slices. -/
abbrev RustDns (L S A C Q P X : Usize) := Dns (Slice U8) L S A C Q P X

open Classical in
/-- The engine `Dns::new` starts, or `none` where it refuses. (`Result` is
not an inductive type here, so its value is read by choice.) -/
noncomputable def startOf (L S A C Q : Usize) (c : Config P X) : Option (RustDns L S A C Q P X) :=
  if h : ∃ st, Dns.new (Slice U8) L S A C Q c = ok (some st) then some (Classical.choose h) else none

theorem startOf_eq {c : Config P X} {e : RustDns L S A C Q P X}
    (hnew : Dns.new (Slice U8) L S A C Q c = ok (some e)) : startOf L S A C Q c = some e := by
  unfold startOf
  split
  · rename_i h
    have hs := (Classical.choose_spec h).symm.trans hnew
    simp only [ok.injEq, Option.some.injEq] at hs
    rw [hs]
  · rename_i h
    exact absurd ⟨e, hnew⟩ h

open Classical in
/-- `Dns::step`'s output (read as the spec's under `cfg`) and next engine. -/
noncomputable def stepOf (cfg : DnsEngine.Config) (st : RustDns L S A C Q P X) (x : Input (Slice U8) S) :
    Option DnsEngine.Output × Option (RustDns L S A C Q P X) :=
  if h : ∃ p, Dns.step sliceOctets st x = ok p then
    ((Classical.choose h).1.map (emitView cfg), some (Classical.choose h).2)
  else (none, some st)

theorem stepOf_eq {cfg : DnsEngine.Config} {st e' : RustDns L S A C Q P X} {x : Input (Slice U8) S}
    {o : Option (Output (Slice U8))}
    (run : Dns.step sliceOctets st x = ok (o, e')) : stepOf cfg st x = (o.map (emitView cfg), some e') := by
  unfold stepOf
  split
  · rename_i h
    have hs := (Classical.choose_spec h).symm.trans run
    simp only [ok.injEq] at hs
    rw [hs]
  · rename_i h
    exact absurd ⟨_, run⟩ h

open Classical in
/-- `Interface.Engine` from the translated `Dns::new` and `Dns::step`. The
configuration map `c` gives the Rust configuration of a spec one. The
engine state keeps the spec configuration it was started with beside the
Rust engine: the view of a queued response reads it (the reply's OPT
offers `udpReceive`, its budget is at most `udpSendLimit`). An input
outside `Covered` or `InputFits` never reaches the engine and changes
nothing. A start the engine refuses is `none`, which `rust_start` rules out
for every configuration that `Fits`. -/
noncomputable def rustEngine (L S A C Q : Usize) (c : DnsEngine.Config → Config P X) :
    DnsEngine.Interface.Engine (Option (DnsEngine.Config × RustDns L S A C Q P X)) where
  start cfg := (startOf L S A C Q (c cfg)).map (cfg, ·)
  step o i := match o with
    | none => (none, none)
    | some (cfg, st) =>
      if h : Covered i ∧ InputFits S.val (viewOf cfg st) i then
        ((stepOf cfg st (encode S i h.1)).1, (stepOf cfg st (encode S i h.1)).2.map (cfg, ·))
      else (none, some (cfg, st))
  view o := match o with
    | none => {}
    | some (cfg, st) => viewOf cfg st

/-- What the engine needs of a configuration: the Rust configuration
agrees with the spec's, and `Dns::new` accepts it. -/
def Fits (L S A C Q : Usize) (c : DnsEngine.Config → Config P X) (cfg : DnsEngine.Config) : Prop :=
  Agrees (c cfg) cfg ∧ Accepts L S A C Q (c cfg)

/-- The engine states reached from the start through inputs the layers
below can supply (`InputBelow`), that have a Rust input (`Covered`) and
that are within the machine limits (`InputFits`). -/
inductive Runs (L S A C Q : Usize) (c : DnsEngine.Config → Config P X) (cfg : DnsEngine.Config) :
    Option (DnsEngine.Config × RustDns L S A C Q P X) → Prop
  | start : Runs L S A C Q c cfg ((rustEngine L S A C Q c).start cfg)
  | step (st : Option (DnsEngine.Config × RustDns L S A C Q P X)) (i : DnsEngine.Input) :
      Runs L S A C Q c cfg st →
      DnsEngine.Interface.InputBelow cfg ((rustEngine L S A C Q c).view st) i → Covered i →
      InputFits S.val ((rustEngine L S A C Q c).view st) i →
      Runs L S A C Q c cfg ((rustEngine L S A C Q c).step st i).2

open Classical in
/-- One step of the engine from a related state. -/
theorem rust_step {c : DnsEngine.Config → Config P X} {cfg : DnsEngine.Config}
    {e : RustDns L S A C Q P X} (h : Rel cfg e (viewOf cfg e))
    (hr : DnsEngine.Interface.Reachable cfg (viewOf cfg e)) (i : DnsEngine.Input)
    (hb : DnsEngine.Interface.InputBelow cfg (viewOf cfg e) i) (hc : Covered i)
    (hf : InputFits S.val (viewOf cfg e) i) :
    ∃ e', ((rustEngine L S A C Q c).step (some (cfg, e)) i).2 = some (cfg, e') ∧
      DnsEngine.Transition cfg (viewOf cfg e) i ((rustEngine L S A C Q c).step (some (cfg, e)) i).1
        (viewOf cfg e') ∧
      Rel cfg e' (viewOf cfg e') ∧ DnsEngine.Interface.Reachable cfg (viewOf cfg e') := by
  have hv := encode_view i hc hf
  have hcf : ClockFits (viewOf cfg e) (normInput i) := by
    cases i <;> exact clockFits_of_inputFits hf
  obtain ⟨o, e', s', run, ht, hrel, hr'⟩ := step_refines h hr (encode S i hc)
    (by rw [hv]; exact inputBelow_normInput hb) (by rw [hv]; exact hcf) (encode_octetsOk i hc)
  rw [hv] at ht
  replace ht := transition_normInput ht
  have hs' := hrel.view_eq
  subst hs'
  have hstep : (rustEngine L S A C Q c).step (some (cfg, e)) i =
      (o.map (emitView cfg), some (cfg, e')) := by
    show (if h : Covered i ∧ InputFits S.val (viewOf cfg e) i then
      ((stepOf cfg e (encode S i h.1)).1, (stepOf cfg e (encode S i h.1)).2.map (cfg, ·))
      else (none, some (cfg, e))) = _
    simp only [show Covered i ∧ InputFits S.val (viewOf cfg e) i from ⟨hc, hf⟩, ↓reduceDIte,
      stepOf_eq run]
    rfl
  rw [hstep]
  exact ⟨e', rfl, ht, hrel, hr'⟩

/-- Every state of a run is a started engine, holding the configuration
it was started with, related to a reachable spec state. -/
theorem runs_rel {c : DnsEngine.Config → Config P X} {cfg : DnsEngine.Config}
    (hadm : DnsEngine.Interface.Admitted cfg) (hfit : Fits L S A C Q c cfg)
    {st : Option (DnsEngine.Config × RustDns L S A C Q P X)} (hrun : Runs L S A C Q c cfg st) :
    ∃ e, st = some (cfg, e) ∧ Rel cfg e (viewOf cfg e) ∧
      DnsEngine.Interface.Reachable cfg (viewOf cfg e) := by
  induction hrun with
  | start =>
    obtain ⟨e, hnew, -, h⟩ := new_initial (B := Slice U8) (c cfg) cfg hfit.1 hadm hfit.2
    have hv := h.view_eq
    refine ⟨e, by simp [rustEngine, startOf_eq hnew], hv ▸ h, ?_⟩
    rw [← hv]
    exact .start
  | step st i _ hb hc hf ih =>
    obtain ⟨e, rfl, h, hr⟩ := ih
    obtain ⟨e', he', -, h', hr'⟩ := rust_step (c := c) h hr i hb hc hf
    exact ⟨e', he', h', hr'⟩

/-- `Obligations.start` for the Rust engine, on every admitted
configuration that fits: `Dns::new` starts, in the spec's initial state. -/
theorem rust_start {c : DnsEngine.Config → Config P X} {cfg : DnsEngine.Config}
    (hadm : DnsEngine.Interface.Admitted cfg) (hfit : Fits L S A C Q c cfg) :
    (∃ e, (rustEngine L S A C Q c).start cfg = some e) ∧
      DnsEngine.Initial cfg ((rustEngine L S A C Q c).view ((rustEngine L S A C Q c).start cfg)) := by
  obtain ⟨e, hnew, hinit, h⟩ := new_initial (B := Slice U8) (c cfg) cfg hfit.1 hadm hfit.2
  have hs : (rustEngine L S A C Q c).start cfg = some (cfg, e) := by
    simp [rustEngine, startOf_eq hnew]
  refine ⟨⟨(cfg, e), hs⟩, ?_⟩
  rw [hs]
  show DnsEngine.Initial cfg (viewOf cfg e)
  rw [← h.view_eq]
  exact hinit

/-- `Obligations.refines` for the Rust engine, partial: from every state of
a run, each step on an input the layers below can supply, that is covered
and within the machine limits, is a spec `Transition` with the same
output. -/
theorem rust_refines {c : DnsEngine.Config → Config P X} {cfg : DnsEngine.Config}
    (hadm : DnsEngine.Interface.Admitted cfg) (hfit : Fits L S A C Q c cfg)
    (st : Option (DnsEngine.Config × RustDns L S A C Q P X)) (i : DnsEngine.Input)
    (hrun : Runs L S A C Q c cfg st)
    (hb : DnsEngine.Interface.InputBelow cfg ((rustEngine L S A C Q c).view st) i) (hc : Covered i)
    (hf : InputFits S.val ((rustEngine L S A C Q c).view st) i) :
    DnsEngine.Transition cfg ((rustEngine L S A C Q c).view st) i
      ((rustEngine L S A C Q c).step st i).1
      ((rustEngine L S A C Q c).view ((rustEngine L S A C Q c).step st i).2) := by
  obtain ⟨e, rfl, h, hr⟩ := runs_rel hadm hfit hrun
  obtain ⟨e', he', ht, -, -⟩ := rust_step (c := c) h hr i hb hc hf
  rw [he']
  exact ht

/-! ## The default configuration fits -/

/-- The spec's default configuration, with no sources and no listeners. -/
def defaultConfig : DnsEngine.Config := { listeners := [], sources := [], unicastAddresses := [] }

/-- The Rust configuration of the spec's defaults. -/
def defaultRust : Config 1#usize 1#usize :=
  { work_limit := 128#u32, max_retained := 65536#u64, max_lookups := 256#u32,
    udp_receive := 4096#u16, udp_minimum := 2000#u32, no_history := 5000#u32,
    retry_limit := 4#u32, tcp_wait := 10000#u64, server_idle := 5000#u64,
    sources := Array.repeat 1#usize Endpoint.ZERO, source_count := 0#usize,
    excluded := Array.repeat 1#usize 0#u16, excluded_count := 0#usize,
    listeners := Array.repeat 1#usize Endpoint.ZERO, listener_count := 0#usize,
    unicast := Array.repeat 1#usize Address.ZERO, unicast_count := 0#usize,
    server_hold_ms := 5000#u64, held_max := 1024#u32 }

theorem defaultConfig_admitted : DnsEngine.Interface.Admitted defaultConfig := by
  unfold DnsEngine.Interface.Admitted DnsEngine.Config.Valid DnsEngine.Interface.ReplySources
  simp [defaultConfig]

/-- The spec's default configuration fits the engine with the default
budgets: 256 lookups at once, 128 units of work each, 65,536 retained
outputs (`L = 256`, `A = 128`, `C = Q = 65536`), one server per lookup. -/
theorem default_fits :
    Fits 256#usize 1#usize 128#usize 65536#usize 65536#usize (fun _ => defaultRust) defaultConfig := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [defaultRust], ?_,
      by simp [defaultRust], ?_, by simp [defaultRust], ?_, by simp [defaultRust], ?_, rfl, rfl⟩
    · simp [defaultRust, defaultConfig]
    · simp [defaultRust, defaultConfig]
    · simp [defaultRust, defaultConfig]
    · simp [defaultRust, defaultConfig]
  · unfold Accepts TablesValid defaultRust
    simp [clockLimit]

end DnsEngineRust

#print axioms DnsEngineRust.encode_view
#print axioms DnsEngineRust.failView_encode
#print axioms DnsEngineRust.rust_step
#print axioms DnsEngineRust.runs_rel
#print axioms DnsEngineRust.rust_start
#print axioms DnsEngineRust.rust_refines
#print axioms DnsEngineRust.default_fits
