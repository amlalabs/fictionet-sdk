import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry

/-! # Queued public SENDs that are not yet ordinary packets

A public `send_slice` queues two kinds of entry that `RetainedSendOf` does not
describe:
- a wildcard, whose local address is zero;
- a datagram from a nonzero local address the host may not hold. Its source
  check is the literal native one: `.Unchecked` until a native check reads it,
  then `.Held` or `.Withdrawn`.

`PublicSourceEntry` is either one, at its row and its index in that row's native
FIFO. Three things stay apart: the Don't Fragment mode the caller asked for
(`df` of the occurrence), the kind of source, and how far its check has come. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- A queued datagram from a nonzero source, its index in its row's native FIFO,
the native source check its entry carries, and the lookup it waits for. -/
structure ExplicitUdpTracked where
  occ : ExplicitUdpOccurrence
  pos : Nat
  check : SourceCheck
  wait : UdpLookup

/-- What the check of a queued entry says of the host at `c`. An unchecked
entry says nothing. -/
def ExplicitUdpTracked.QueuedPhase (t : ExplicitUdpTracked) (c : Cfg) : Prop :=
  match t.check with
  | .Unchecked => True
  | .Held => toAddress t.occ.source ∈ hostAddressesOf c
  | .Withdrawn => toAddress t.occ.source ∉ hostAddressesOf c
  | _ => False

theorem ExplicitUdpTracked.QueuedPhase.named {t : ExplicitUdpTracked} {c : Cfg} (h : t.QueuedPhase c) :
    NamedCheck t.check := by
  obtain ⟨_, _, check, _⟩ := t
  cases check with
  | Unchecked => exact .inl rfl
  | Held => exact .inr (.inl rfl)
  | Withdrawn => exact .inr (.inr rfl)
  | Unspecified | Revoked => exact h.elim

/-- The datagram of a queued entry, whatever its check. -/
inductive PublicSourceOccurrence where
  | wildcard (occ : ColdWildcardOccurrence)
  | named (occ : ExplicitUdpOccurrence)
  /-- It was queued from 0.0.0.0 under a permission, to any remote. -/
  | bootstrap (occ : BootstrapUdpOccurrence)

def PublicSourceOccurrence.slot : PublicSourceOccurrence → Usize
  | .wildcard occ => occ.slot
  | .named occ => occ.slot
  | .bootstrap occ => occ.slot

/-- Whether it goes to an IPv6 remote, so that Link may have to resolve a hop. -/
def PublicSourceOccurrence.isV6 : PublicSourceOccurrence → Prop
  | .wildcard occ => occ.family = .v6
  | .named occ => ∃ o, occ.remote = .V6 o
  | .bootstrap _ => False

def PublicSourceOccurrence.remote : PublicSourceOccurrence → addresses.Address
  | .wildcard occ => occ.remote
  | .named occ => occ.remote
  | .bootstrap occ => .V4 occ.remote

def PublicSourceOccurrence.srcPort : PublicSourceOccurrence → U16
  | .wildcard occ => occ.srcPort
  | .named occ => occ.srcPort
  | .bootstrap occ => occ.srcPort

def PublicSourceOccurrence.dstPort : PublicSourceOccurrence → U16
  | .wildcard occ => occ.dstPort
  | .named occ => occ.dstPort
  | .bootstrap occ => occ.dstPort

def PublicSourceOccurrence.hop : PublicSourceOccurrence → Option U8
  | .wildcard occ => occ.hop
  | .named occ => occ.hop
  | .bootstrap occ => occ.hop

def PublicSourceOccurrence.df : PublicSourceOccurrence → fictionet_interface_datagrams.DfMode
  | .wildcard occ => occ.df
  | .named occ => occ.df
  | .bootstrap occ => occ.df

def PublicSourceOccurrence.payload : PublicSourceOccurrence → List U8
  | .wildcard occ => occ.payload
  | .named occ => occ.payload
  | .bootstrap occ => occ.payload

/-- How many octets of IP options its `payload` begins with. -/
def PublicSourceOccurrence.options : PublicSourceOccurrence → fictionet_interface_datagrams.Leading
  | .wildcard occ => occ.options
  | .named occ => occ.options
  | .bootstrap occ => occ.options

theorem PublicSourceOccurrence.fit : (occ : PublicSourceOccurrence) → UdpOptionsFit occ.remote occ.options occ.payload.length
  | .wildcard occ => occ.fit
  | .named occ => occ.fit
  | .bootstrap occ => occ.fit

/-- Only a datagram from 0.0.0.0 goes out while the host acquires its address. -/
def PublicSourceOccurrence.initializing : PublicSourceOccurrence → Bool
  | .wildcard _ | .named _ => false
  | .bootstrap _ => true

/-- A queued entry outside the ordinary run. -/
inductive PublicSourceEntry where
  | wildcard (t : ColdWildcardTracked)
  | named (t : ExplicitUdpTracked)
  | bootstrap (t : BootstrapUdpTracked)

def PublicSourceEntry.occ : PublicSourceEntry → PublicSourceOccurrence
  | .wildcard t => .wildcard t.occ
  | .named t => .named t.occ
  | .bootstrap t => .bootstrap t.occ

def PublicSourceEntry.slot (e : PublicSourceEntry) : Usize := e.occ.slot

def PublicSourceEntry.pos : PublicSourceEntry → Nat
  | .wildcard t => t.pos
  | .named t => t.pos
  | .bootstrap t => t.pos

/-- The IPv6 lookup it waits for. A datagram from 0.0.0.0 goes to IPv4 and waits for none. -/
def PublicSourceEntry.wait : PublicSourceEntry → UdpLookup
  | .wildcard t => t.wait
  | .named t => t.wait
  | .bootstrap _ => .none

/-- The native entry `m` over the octets `pay` holds this datagram, with its check. -/
def PublicSourceEntry.Holds (e : PublicSourceEntry) (pay : List U8) (m : Meta) : Prop :=
  match e with
  | .wildcard t => ColdWildcardEntryMatch t.occ t.check pay m
  | .named t => ExplicitUdpEntry t.occ t.check pay m
  | .bootstrap t => BootstrapUdpEntry t.occ t.check pay m

/-- The native entry `m` over the octets `pay` is this one. -/
structure PublicSourceEntry.Match (e : PublicSourceEntry) (pay : List U8) (m : Meta) : Prop where
  entry : e.Holds pay m
  wait : m.wait_v6 = e.wait.native

/-- What its check says of the host. -/
def PublicSourceEntry.QueuedPhase (e : PublicSourceEntry) (c : Cfg) : Prop :=
  match e with
  | .wildcard t => t.QueuedPhase c
  | .named t => t.QueuedPhase c
  | .bootstrap _ => c.boot = .Acquiring

/-- An entry outside the ordinary run is read by the datagram it stands for. -/
theorem PublicSourceEntry.Match.same {e : PublicSourceEntry} {pay pay' : List U8} {m m' : Meta}
    (h : e.Match pay m) (same_ : waitingOf pay' m' = waitingOf pay m) : e.Match pay' m' := by
  obtain ⟨hLocal, hRemote, hPort, hLen, hEntry, hWait, hOct⟩ := Waiting.mk.inj same_
  refine ⟨?_, hWait.trans h.wait⟩
  cases e with
  | wildcard t => exact ColdWildcardEntryMatch.same h.entry same_
  | named t =>
    have entry : ExplicitUdpEntry t.occ t.check pay m := h.entry
    exact (⟨hLocal.trans entry.localEq, hRemote.trans entry.remoteEq, hPort.trans entry.portEq,
      hEntry.trans entry.entryEq, hOct.trans entry.octetsEq, by rw [hLen]; exact entry.lenEq,
      by rw [hRemote, hLen]; exact entry.allowed⟩ :
      ExplicitUdpEntry t.occ t.check pay' m')
  | bootstrap t => exact BootstrapUdpEntry.same (pay := pay) (m := m) h.entry same_

theorem PublicSourceEntry.Match.allowed {e : PublicSourceEntry} {pay : List U8} {m : Meta} (h : e.Match pay m) :
    LengthAllowed m.remote m.len := by
  cases e with
  | wildcard _ => exact ColdWildcardEntryMatch.allowed h.entry
  | named _ => exact ExplicitUdpEntry.allowed h.entry
  | bootstrap _ => exact BootstrapUdpEntry.allowed h.entry

theorem PublicSourceEntry.Match.octets {e : PublicSourceEntry} {pay pay' : List U8} {m : Meta}
    (h : e.Match pay m) (same_ : octetsOf pay' m = octetsOf pay m) : e.Match pay' m :=
  h.same (by unfold waitingOf; rw [same_])

theorem ExplicitUdpEntry.not_bootstrap {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {pay : List U8} {m : Meta}
    (entry : ExplicitUdpEntry occ sc pay m) (named : NamedCheck sc) : ¬ IsBootstrapMeta m := by
  rintro ⟨_, _, _, _, _, _, is_, two⟩
  rw [entry.entryEq] at is_
  injection is_ with _ is_
  rcases named with n | n | n <;> rcases two with z | z <;> rw [← is_, n] at z <;> cases z

/-- The native entry of a wildcard or a named source was not queued under a
permission. -/
theorem PublicSourceEntry.Match.not_bootstrap {e : PublicSourceEntry} {pay : List U8} {m : Meta} {c : Cfg}
    (phase : e.QueuedPhase c) (match_ : e.Match pay m) (other : ∀ t, e ≠ .bootstrap t) : ¬ IsBootstrapMeta m := by
  cases e with
  | bootstrap t => exact (other t rfl).elim
  | named t => exact ExplicitUdpEntry.not_bootstrap match_.entry (ExplicitUdpTracked.QueuedPhase.named phase)
  | wildcard t =>
    rintro ⟨_, _, _, _, _, _, entry, two⟩
    have is_ := (show ColdWildcardEntryMatch t.occ t.check pay m from match_.entry).entryEq
    rw [entry] at is_
    injection is_ with _ is_
    rcases ColdWildcardTracked.QueuedPhase.cases phase with n | n <;> rcases two with z | z <;>
      rw [← is_, z] at n <;> cases n

/-- Index `k` of row `i`'s native FIFO holds one of `entries`. -/
def publicSourceAt (entries : List PublicSourceEntry) (i : Usize) (k : Nat) : Bool :=
  entries.any fun e => decide (e.slot = i ∧ e.pos = k)

/-- The native entries of row `i` from index `k` on that are ordinary, in FIFO
order. -/
def publicOrdinaryFrom (entries : List PublicSourceEntry) (i : Usize) (k : Nat) (es : List Meta) : List Meta :=
  ((es.zipIdx k).filter fun e => !publicSourceAt entries i e.2).map Prod.fst

theorem publicSourceAt_iff {entries : List PublicSourceEntry} {i : Usize} {k : Nat} :
    publicSourceAt entries i k = true ↔ ∃ e ∈ entries, e.slot = i ∧ e.pos = k := by
  simp [publicSourceAt]

theorem publicSourceAt_congr {entries entries' : List PublicSourceEntry} {i : Usize}
    (same_ : ∀ e, e.slot = i → (e ∈ entries' ↔ e ∈ entries)) (k : Nat) :
    publicSourceAt entries' i k = publicSourceAt entries i k := by
  rw [Bool.eq_iff_iff, publicSourceAt_iff, publicSourceAt_iff]
  exact ⟨fun ⟨e, h, s, p⟩ => ⟨e, (same_ e s).mp h, s, p⟩, fun ⟨e, h, s, p⟩ => ⟨e, (same_ e s).mpr h, s, p⟩⟩

theorem publicOrdinaryFrom_congr {entries entries' : List PublicSourceEntry} {i : Usize} {k : Nat}
    {es : List Meta}
    (same_ : ∀ j, k ≤ j → j < k + es.length → publicSourceAt entries' i j = publicSourceAt entries i j) :
    publicOrdinaryFrom entries' i k es = publicOrdinaryFrom entries i k es := by
  unfold publicOrdinaryFrom
  congr 1
  refine List.filter_congr fun e he => ?_
  obtain ⟨lo, hi, _⟩ := List.mem_zipIdx he
  rw [same_ e.2 lo hi]

theorem publicOrdinaryFrom_append (entries : List PublicSourceEntry) (i : Usize) (k : Nat)
    (es later : List Meta) :
    publicOrdinaryFrom entries i k (es ++ later) =
      publicOrdinaryFrom entries i k es ++ publicOrdinaryFrom entries i (k + es.length) later := by
  simp [publicOrdinaryFrom, List.zipIdx_append]

theorem publicOrdinaryFrom_one {entries : List PublicSourceEntry} {i : Usize} {k : Nat} (m : Meta) :
    publicOrdinaryFrom entries i k [m] = if publicSourceAt entries i k then [] else [m] := by
  cases h : publicSourceAt entries i k <;> simp [publicOrdinaryFrom, h]

theorem publicOrdinaryFrom_waited (entries : List PublicSourceEntry) (i : Usize) (k : Nat)
    {pay pay' : List U8} {es waited : List Meta} (older : waited.map (waitingOf pay') = es.map (waitingOf pay)) :
    (publicOrdinaryFrom entries i k waited).map (waitingOf pay') =
      (publicOrdinaryFrom entries i k es).map (waitingOf pay) :=
  older_picked older k fun j => !publicSourceAt entries i j

theorem mem_of_publicOrdinaryFrom {entries : List PublicSourceEntry} {i : Usize} {k : Nat} {es : List Meta}
    {m : Meta} (h : m ∈ publicOrdinaryFrom entries i k es) : m ∈ es := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, _, hEq⟩ := List.mem_zipIdx (List.mem_filter.mp he).1
  rw [hEq]; exact List.getElem_mem _

end StackGlue.Poll
