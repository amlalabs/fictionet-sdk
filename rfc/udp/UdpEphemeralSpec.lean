/-!
# Ephemeral ports, written from RFC 6056 alone

RFC 6056 (Recommendations for Transport-Protocol Port Randomization) states
how a host selects an ephemeral port: from which range, by which
algorithms, and what the port selected must satisfy. `UdpHostSpec` uses it
for a request to create a receive port that names no port (`BindAllowed`):
RFC 6056 3.5, "There exist some applications that contain the following code
sequence: s = socket(); bind(s, IP_address, port = *); In some BSD-derived
systems, the call to bind() will result in the selection of an ephemeral
port number."

Each rule quotes the RFC sentence it states, copied from the RFC text.
RFC 6056 1 states that the key words MUST, MUST NOT, REQUIRED, SHALL,
SHALL NOT, SHOULD, SHOULD NOT, RECOMMENDED, MAY, and OPTIONAL are to be
interpreted as described in RFC 2119.

A selection is described by what it may give: a port, or the pseudocode's
`ERROR` (`none`). `Selects` states every result the RFC allows, given the
host's facts (`Facts`: its range, its algorithm, its list of ports not to
allocate), and `Facts.Recommended` adds the SHOULDs.

## MUST and MUST NOT index

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| RFC 6056 5 | "Systems that support numerous applications resulting in large lists of unavailable ports, or that use the IANA Registered Ports without modification, MUST NOT use Algorithm 1." | `Facts.Permitted`, `Selects` |
| RFC 6056 2.2 | "the selection of ephemeral port numbers must result in a unique five-tuple" (lower case, the definition the algorithms check with check_suitable_port) | `SuitableCheck`, `Selects` |
| RFC 6056 2.2, 3.3.1 to 3.3.5 | A selection tries num_ephemeral ports of the range in its algorithm's order and gives the first that check_suitable_port accepts, or ERROR | `Candidates`, `Selects` |

## SHOULD and MAY index

| RFC section | Recommendation or option | Definition stating it |
| --- | --- | --- |
| RFC 6056 3.2 | "ephemeral port selection algorithms should use the whole range 1024-65535" (RFC 6056 3.2); "Ephemeral port selection algorithms SHOULD use the largest possible port range" (RFC 6056 3.2) | `Facts.Recommended` (`Range.whole`) |
| RFC 6056 3.2 | "port numbers that may be needed for providing a particular service at the local host SHOULD NOT be included in the pool of port numbers available for ephemeral port randomization" | `Facts.Recommended` (`services`) |
| RFC 6056 3.2 | "administrators should identify services that may be offered by the local host and SHOULD exclude only the corresponding registered ports" | `Facts.Recommended` (`Registered`) |
| RFC 6056 3.3 | "Ephemeral port selection algorithms SHOULD obfuscate the selection of their ephemeral ports" | `Facts.Recommended` (`Algorithm.Obfuscates`) |
| RFC 6056 2.2 | check_suitable_port "may, in addition, check that the port number is not in use for a connection in the LISTEN or CLOSED states and that the port number is not in the list of port numbers that should not be allocated as ephemeral ports" (RFC 6056 2.2) | `SuitableCheck` |
| RFC 6056 3.3 | The algorithms that "could be implemented in order to obfuscate the selection of ephemeral port numbers" | `Algorithm`, `Candidates` |

## Left out, with the reason

* RFC 6056 4 (NAPT): its SHOULDs are for a "NAPT", which translates the
  ports of packets it forwards; UDP selects the ports of its own receive
  ports.
* RFC 6056 3.1 on TCP's LISTEN state, the SCTP_REUSE_PORT option, and the
  DCCP Service Code: "Port numbers that are currently in use by a TCP in the
  LISTEN state should not be allowed for use as ephemeral ports", and the
  stricter rule for "a TCP in the LISTEN or CLOSED states". They name other
  transport protocols. A port UDP has in use is the port of one of its
  receive ports (`SuitableCheck`'s `inUse`).
* RFC 6056 3.4, the secret key of F() and G(): "the secret key should be of
  a reasonable length. Key lengths of 128 bits should be adequate", and when
  to change it. F() and G() are the host's ("The function F() should be a
  cryptographic hash function like MD5", RFC 6056 3.3.3); a selection here
  takes their values, any value the variables hold (`Candidates`).
* RFC 6056 3.5's "Transport protocols implementing Algorithm 3 or Algorithm
  4 should consider using Algorithm 2 when facing the scenario just
  described" and its "lazy binding" alternative: lower case advice, not an
  RFC 2119 keyword. When a remote endpoint is absent (`req.remote = none`),
  `Udp.Host.EphemeralSelects` disallows Algorithms 3 and 4 (RFC 6056 3.3.3,
  3.5); when a remote endpoint is present, `SelectsFor` takes `F()`'s value
  from the environment-supplied `Draw`.
* RFC 6056 5 on the offsets of F() ("If the local offset function F() ...
  results in identical offsets for different inputs at greater frequency
  than would be expected by chance, the port-offset mechanism proposed in
  this document would have a reduced effect") and on the source of the
  secret key: they describe F() and the key, which are the host's.
-/

namespace Udp.Ephemeral

/-! ## The ephemeral port range (RFC 6056 2.1, 3.2) -/

/-- The range ephemeral ports are selected from: the pseudocode's
`min_ephemeral` and `max_ephemeral`, both included. A port is 16 bits
("the 16-bit port range of TCP and UDP", RFC 6056 2.1), and port 0 is never
an allocated ephemeral port:
"Source Port is an optional field, when meaningful, it indicates the port of
the sending process, and may be assumed to be the port to which a reply
should be addressed in the absence of any other information. If not used, a
value of zero is inserted." (RFC 768 Fields).
RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero."

RFC 6056 2.1: "IANA has reserved the following use of the 16-bit port range
of TCP and UDP: o The Well-Known Ports, 0 through 1023. o The Registered
Ports, 1024 through 49151 o The Dynamic and/or Private Ports, 49152 through
65535 The dynamic port range defined by IANA consists of the 49152-65535
range, and is meant for the selection of ephemeral ports."

RFC 6056 3.2: "As mentioned in Section 2.1, the dynamic ports consist of the
range 49152-65535. However, ephemeral port selection algorithms should use
the whole range 1024-65535." -/
structure Range where
  min : Nat
  max : Nat
  nonzero : 1 ≤ min := by decide
  ordered : min ≤ max
  fits : max < 65536
  deriving DecidableEq

/-- RFC 6056 3.3.1: "num_ephemeral = max_ephemeral - min_ephemeral + 1". -/
def Range.count (r : Range) : Nat := r.max - r.min + 1

/-- The port is in the range. -/
def Range.Contains (r : Range) (port : Nat) : Prop := r.min ≤ port ∧ port ≤ r.max

instance (r : Range) (port : Nat) : Decidable (r.Contains port) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- RFC 6056 2.1: "The dynamic port range defined by IANA consists of the
49152-65535 range". -/
def Range.dynamic : Range := ⟨49152, 65535, by decide, by decide, by decide⟩

/-- RFC 6056 3.2: "the whole range 1024-65535". -/
def Range.whole : Range := ⟨1024, 65535, by decide, by decide, by decide⟩

/-- RFC 6056 2.1: "The Registered Ports, 1024 through 49151". -/
def Registered (port : Nat) : Prop := 1024 ≤ port ∧ port ≤ 49151

instance (port : Nat) : Decidable (Registered port) := inferInstanceAs (Decidable (_ ∧ _))

/-- The port `i` places after the range's `start`-th port, from `max` going on
at `min` (`start` counted from `min`). -/
def Range.after (r : Range) (start i : Nat) : Nat := r.min + (start + i) % r.count

/-! ## The algorithms (RFC 6056 2.2, 3.3) -/

/-- RFC 6056 3.3.1, the note on Algorithm 1: "random() is a function that
returns a 32-bit pseudo-random unsigned integer number. Note that the output
needs to be unpredictable, and typical implementations of POSIX random()
function do not necessarily meet this requirement." -/
def Random (x : Nat) : Prop := x < 2 ^ 32

/-- The algorithms of RFC 6056 2.2 and 3.3. RFC 6056 3.3: "The following
subsections describe a number of algorithms that could be implemented in
order to obfuscate the selection of ephemeral port numbers."
* `traditional`: RFC 6056 2.2, "Traditional BSD Port Selection Algorithm".
* `simple`: RFC 6056 3.3.1, "Algorithm 1: Simple Port Randomization Algorithm".
* `random`: RFC 6056 3.3.2, "Algorithm 2: Another Simple Port Randomization
  Algorithm".
* `hash`: RFC 6056 3.3.3, "Algorithm 3: Simple Hash-Based Port Selection Algorithm".
* `doubleHash`: RFC 6056 3.3.4, "Algorithm 4: Double-Hash Port Selection Algorithm".
* `randomIncrements n`: RFC 6056 3.3.5, "Algorithm 5: Random-Increments Port
  Selection Algorithm", with `N = n`: “the value of "N" should be
  configurable so that system administrators can make the trade-off for
  themselves.” -/
inductive Algorithm where
  | traditional
  | simple
  | random
  | hash
  | doubleHash
  | randomIncrements (n : Nat)
  deriving DecidableEq

/-- What a selection depends on that is the host's.
* `range`: `min_ephemeral` and `max_ephemeral` (RFC 6056 3.2).
* `algorithm`: the host's selection algorithm.
* `unavailable`: RFC 6056 3.2: "A possible workaround for this potential
  problem would be to maintain a local list of the port numbers that should
  not be allocated as ephemeral ports. Thus, before allocating a port number,
  the ephemeral port selection function would check this list, avoiding the
  allocation of ports that may be needed for specific applications."
* `services`: the "port numbers that may be needed for providing a
  particular service at the local host" (RFC 6056 3.2).
* `largeLists`: the system is one of RFC 6056 5's "Systems that support
  numerous applications resulting in large lists of unavailable ports, or
  that use the IANA Registered Ports without modification".
* `bits`: the width of the algorithms' unsigned variables, at least 16 bits so
  the variables can hold every 16-bit port number without collapsing the
  offset. "All the variables (in this and all the algorithms discussed in this
  document) are unsigned integers." (RFC 6056 3.3.1). “Both the "offset" and
  "next_ephemeral" variables may take any value within the storage type
  range since we are restricting the resulting port in a similar way as in
  Algorithm 1 (described in Section 3.3.1). This allows us to simply
  increment the "next_ephemeral" variable and rely on the unsigned integer to
  wrap around.” (RFC 6056 3.3.3). RFC 6056 3.3.4: "The system would keep an
  array of TABLE_LENGTH short integers" (16 bits). -/
structure Facts where
  range : Range
  algorithm : Algorithm
  unavailable : List Nat := []
  services : List Nat := []
  largeLists : Bool := false
  bits : Nat := 32
  bitsWide : 16 ≤ bits := by decide

/-- The traditional BSD algorithm, from `next_ephemeral = next` (RFC 6056
2.2):

```
/* Initialization at system boot time. Could be random */
next_ephemeral = min_ephemeral;
/* Ephemeral port selection function */
count = max_ephemeral - min_ephemeral + 1;
do {
    port = next_ephemeral;
    if (next_ephemeral == max_ephemeral) {
        next_ephemeral = min_ephemeral;
    } else {
        next_ephemeral++;
    }
    if (check_suitable_port(port))
        return port;
    count--;
} while (count > 0);
return ERROR;
```

The ports it checks, in order. `next_ephemeral` starts at `min_ephemeral`
and only moves within the range, so `next` is in the range. -/
def traditionalPorts (r : Range) (next : Nat) : List Nat :=
  (List.range r.count).map (r.after (next - r.min))

/-- Algorithm 1, with `x` the value of `random()` (RFC 6056 3.3.1):

```
/* Ephemeral port selection function */
num_ephemeral = max_ephemeral - min_ephemeral + 1;
next_ephemeral = min_ephemeral + (random() % num_ephemeral);
count = num_ephemeral;
do {
    if(check_suitable_port(port))
            return next_ephemeral;
    if (next_ephemeral == max_ephemeral) {
        next_ephemeral = min_ephemeral;
    } else {
        next_ephemeral++;
    }
    count--;
} while (count > 0);
return ERROR;
```

The ports it checks, in order. The pseudocode checks `port` and returns
`next_ephemeral`; no other line sets `port`, so the port checked is
`next_ephemeral`, the one returned. -/
def simplePorts (r : Range) (x : Nat) : List Nat :=
  (List.range r.count).map (r.after (x % r.count))

/-- Algorithm 2, with `xs` the values of `random()` in order (RFC 6056
3.3.2):

```
/* Ephemeral port selection function */
num_ephemeral = max_ephemeral - min_ephemeral + 1;
next_ephemeral = min_ephemeral + (random() % num_ephemeral);
count = num_ephemeral;
do {
    if(check_suitable_port(port))
            return next_ephemeral;
    next_ephemeral = min_ephemeral + (random() % num_ephemeral);
    count--;
} while (count > 0);
return ERROR;
```

The ports it checks, in order: one for each of `num_ephemeral` values (the
value drawn after the last check is never checked). As in Algorithm 1, the
port checked is `next_ephemeral`. -/
def randomPorts (r : Range) (xs : List Nat) : List Nat :=
  xs.map (fun x => r.min + x % r.count)

/-- Algorithm 3, from `next_ephemeral = next` with `offset` the value of
`F(local_IP, remote_IP, remote_port, secret_key)`, in unsigned integers of
`bits` bits (RFC 6056 3.3.3):

```
/* Initialization at system boot time. Could be random. */
next_ephemeral = 0;
/* Ephemeral port selection function */
num_ephemeral = max_ephemeral - min_ephemeral + 1;
offset = F(local_IP, remote_IP, remote_port, secret_key);
count = num_ephemeral;
do {
    port = min_ephemeral +
           (next_ephemeral + offset) % num_ephemeral;
    next_ephemeral++;
    if(check_suitable_port(port))
        return port;
    count--;
} while (count > 0);
return ERROR;
```

The ports it checks, in order. -/
def hashPorts (r : Range) (bits next offset : Nat) : List Nat :=
  (List.range r.count).map
    (fun i => r.min + ((next + i) % 2 ^ bits + offset) % 2 ^ bits % r.count)

/-- Algorithm 4, with `offset` the value of `F(local_IP, remote_IP,
remote_port, secret_key1)` and `entry` the value of `table[index]`,
`index` being `G(local_IP, remote_IP, remote_port, secret_key2)` (RFC 6056
3.3.4):

```
/* Initialization at system boot time */
for(i = 0; i < TABLE_LENGTH; i++)
    table[i] = random() % 65536;
/* Ephemeral port selection function */
num_ephemeral = max_ephemeral - min_ephemeral + 1;
offset = F(local_IP, remote_IP, remote_port, secret_key1);
index = G(local_IP, remote_IP, remote_port, secret_key2);
count = num_ephemeral;
do {
    port = min_ephemeral + (offset + table[index]) % num_ephemeral;
    table[index]++;
    if(check_suitable_port(port))
        return port;
   count--;
} while (count > 0);
return ERROR;
```

The ports it checks, in order. "The system would keep an array of
TABLE_LENGTH short integers": an entry is 16 bits, so `table[index]++` goes
from 65535 to 0. -/
def doubleHashPorts (r : Range) (bits offset entry : Nat) : List Nat :=
  (List.range r.count).map
    (fun i => r.min + (offset + (entry + i) % 65536) % 2 ^ bits % r.count)

/-- Algorithm 5, from `next_ephemeral = next` with `xs` the values of
`random()` in order and `N = n` (RFC 6056 3.3.5):

```
/* Initialization code at system boot time. */
next_ephemeral = random() % 65536;   /* Initialization value */
N = 500;                             /* Determines the trade-off */
/* Ephemeral port selection function */
num_ephemeral = max_ephemeral - min_ephemeral + 1;
count = num_ephemeral;
do {
    next_ephemeral = next_ephemeral + (random() % N) + 1;
    port = min_ephemeral + (next_ephemeral % num_ephemeral);
    if(check_suitable_port(port))
            return port;
     count--;
} while (count > 0);
return ERROR;
```

The ports it checks, in order. -/
def incrementPorts (r : Range) (bits n : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | next, x :: xs =>
    let next' := (next + x % n + 1) % 2 ^ bits
    (r.min + next' % r.count) :: incrementPorts r bits n next' xs

/-- The environment-supplied inputs to one ephemeral port selection: the
algorithm's persisted state (`next`, `entry`), the outputs of `random()`
(`rand`, `rands`), and the host's secret-keyed offset `F()` (`offset`).

"random() is a function that returns a 32-bit pseudo-random unsigned integer
number.  Note that the output needs to be unpredictable, and typical
implementations of POSIX random() function do not necessarily meet this
requirement." (RFC 6056 3.3.1).
"The remote IP address is the primary separator and must be included in the
offset calculation." (RFC 6056 3.3.3).

Passing `Draw` as an external environment input (`SelectsFor`) prevents an
implementation from picking zero entropy (`x = 0`, `offset = 0`, or all-zero
`rands` causing Algorithm 2 to return ERROR while free ports remain). -/
structure Draw where
  next : Nat := 0
  rand : Nat := 0
  rands : List Nat := []
  offset : Nat := 0
  entry : Nat := 0

/-- Whether an environment draw is well-formed for the host's facts `f`:
`next_ephemeral` within the range for the traditional algorithm, unsigned
integers of `bits` bits for Algorithms 3 and 5 and `F()`, 32-bit `random()`
outputs, 16-bit `table[index]`, and positive `N` for Algorithm 5. -/
def Draw.Valid (f : Facts) (d : Draw) : Prop :=
  match f.algorithm with
  | .traditional => f.range.Contains d.next
  | .simple => Random d.rand
  | .random => d.rands.length = f.range.count ∧ ∀ x ∈ d.rands, Random x
  | .hash => d.next < 2 ^ f.bits ∧ d.offset < 2 ^ f.bits
  | .doubleHash => d.offset < 2 ^ f.bits ∧ d.entry < 65536
  | .randomIncrements n =>
    0 < n ∧ d.next < 2 ^ f.bits ∧ d.rands.length = f.range.count ∧ ∀ x ∈ d.rands, Random x

/-- The deterministic candidate port sequence for facts `f` and environment
draw `d`. -/
def candidatesFor (f : Facts) (d : Draw) : List Nat :=
  match f.algorithm with
  | .traditional => traditionalPorts f.range d.next
  | .simple => simplePorts f.range d.rand
  | .random => randomPorts f.range d.rands
  | .hash => hashPorts f.range f.bits d.next d.offset
  | .doubleHash => doubleHashPorts f.range f.bits d.offset d.entry
  | .randomIncrements n => incrementPorts f.range f.bits n d.next d.rands

/-- The ports a selection by the host's algorithm checks, in order, for some
valid environment draw `d`. Note: this existential projection captures only
single-step candidate-loop structure, not unpredictability/entropy across
calls; use `SelectsFor` with an environment-supplied `Draw` to bind the
implementation to external randomness and secret-keyed hashes. -/
def Candidates (f : Facts) (ports : List Nat) : Prop :=
  ∃ d : Draw, d.Valid f ∧ ports = candidatesFor f d

/-! ## check_suitable_port (RFC 6056 2.2) -/

/-- `check` is a `check_suitable_port`, for the five-tuples a port would
give (`unique`), the ports in use (`inUse`), and the host's list of ports
not to allocate (`unavailable`).

RFC 6056 2.2: "As each communication instance is identified by the
five-tuple {protocol, local IP address, local port, remote IP address,
remote port}, the selection of ephemeral port numbers must result in a
unique five-tuple." And its note: "check_suitable_port() is a function that
checks whether the resulting port number is acceptable as an ephemeral port.
That is, it checks whether the resulting port number is unique and may, in
addition, check that the port number is not in use for a connection in the
LISTEN or CLOSED states and that the port number is not in the list of port
numbers that should not be allocated as ephemeral ports."

So it accepts only a port that gives a unique five-tuple, and it refuses one
that does only when that port is in use or on the list. -/
structure SuitableCheck (unique inUse : Nat → Prop) (unavailable : List Nat)
    (check : Nat → Bool) : Prop where
  accepts_unique : ∀ port, check port = true → unique port
  refuses_for_reason : ∀ port, check port = false →
    ¬ unique port ∨ inUse port ∨ port ∈ unavailable

/-! ## A selection -/

/-- RFC 6056 5: "This specification recommends including the whole range
1024-65535 for the selection of ephemeral ports, and suggests that an
implementation maintains a list of those port numbers that should not be
made available for ephemeral port selection. If the list of port numbers
that are not available is significant, Algorithm 1 may be highly biased and
generate predictable ports, as noted in Section 3.3.1. In particular, if the
list of IANA Registered Ports is accepted as the local list of port numbers
that should not be made available, certain ports may result with 500 times
the probability of other ports. Systems that support numerous applications
resulting in large lists of unavailable ports, or that use the IANA
Registered Ports without modification, MUST NOT use Algorithm 1." -/
def Facts.Permitted (f : Facts) : Prop :=
  (f.largeLists = true ∨ ∀ p, Registered p → p ∈ f.unavailable) → f.algorithm ≠ .simple

instance (f : Facts) : Decidable f.Permitted :=
  if ha : f.algorithm = .simple then
    if hl : f.largeLists = true then
      isFalse (fun h => h (Or.inl hl) ha)
    else if hr : (List.range 48128).all (fun i => decide ((1024 + i) ∈ f.unavailable)) = true then
      isFalse (fun h => h (Or.inr fun p ⟨hp1, hp2⟩ => by
        have hmem := List.all_eq_true.1 hr (p - 1024) (List.mem_range.2 (by omega))
        have heq : 1024 + (p - 1024) = p := by omega
        rw [heq] at hmem
        exact of_decide_eq_true hmem) ha)
    else
      isTrue (fun h _ => by
        rcases h with h | h
        · exact hl h
        · apply hr
          rw [List.all_eq_true]
          intro i hi
          have hi' := List.mem_range.1 hi
          exact decide_eq_true (h (1024 + i) ⟨by omega, by omega⟩))
  else
    isTrue (fun _ => ha)

/-- Every result the RFC allows for a selection driven by the
environment-supplied draw `d`: the first port in `candidatesFor f d` that
`check_suitable_port` accepts, or ERROR (`none`) when it accepts none of
them, by an algorithm the system may use.

Each algorithm's pseudocode tries `count = num_ephemeral` ports, in its own
order (`candidatesFor f d`), returns the first for which
`check_suitable_port(port)` holds, and otherwise ends with "return ERROR".
`unique` and `inUse` are the transport's reading of a unique five-tuple and
of a port in use (`SuitableCheck`). -/
def SelectsFor (f : Facts) (d : Draw) (unique inUse : Nat → Prop) (result : Option Nat) : Prop :=
  f.Permitted ∧ d.Valid f ∧ ∃ check, SuitableCheck unique inUse f.unavailable check ∧
    result = (candidatesFor f d).find? check

/-- Existential projection of `SelectsFor` over some valid draw `d`. Captures
single-step candidate-loop structure and five-tuple uniqueness, not
unpredictability or entropy across calls. -/
def Selects (f : Facts) (unique inUse : Nat → Prop) (result : Option Nat) : Prop :=
  ∃ d : Draw, SelectsFor f d unique inUse result

/-- The algorithm obfuscates the selection: one of Algorithms 1 to 5. RFC
6056 3.5: "The algorithm described in Section 2.2 is the traditional
ephemeral port selection algorithm implemented in BSD-derived systems. It
generates a global sequence of ephemeral port numbers, which makes it
trivial for an attacker to predict the port number that will be used for a
future transport protocol instance." -/
def Algorithm.Obfuscates : Algorithm → Prop
  | .traditional => False
  | _ => True

instance (a : Algorithm) : Decidable a.Obfuscates := by
  cases a <;> unfold Algorithm.Obfuscates <;> infer_instance

/-- The host's facts with the SHOULDs of RFC 6056 3.2 and 3.3.
* RFC 6056 3.2: "ephemeral port selection algorithms should use the whole
  range 1024-65535." "Ephemeral port selection algorithms SHOULD use the
  largest possible port range, since this reduces the chances of an off-path
  attacker of guessing the selected port numbers."
* RFC 6056 3.2: "As a result, port numbers that may be needed for providing
  a particular service at the local host SHOULD NOT be included in the pool
  of port numbers available for ephemeral port randomization." A port on the
  list (`unavailable`) is not in that pool.
* RFC 6056 3.2: "Rather than naively excluding all the registered ports,
  administrators should identify services that may be offered by the local
  host and SHOULD exclude only the corresponding registered ports." (RFC 6056
  3.2).
* RFC 6056 3.3: "Ephemeral port selection algorithms SHOULD obfuscate the
  selection of their ephemeral ports, since this helps to mitigate a number
  of attacks that depend on the attacker's ability to guess or know the
  five-tuple that identifies the transport-protocol instance to be
  attacked." -/
def Facts.Recommended (f : Facts) : Prop :=
  f.range = Range.whole ∧
    (∀ port ∈ f.services, f.range.Contains port → port ∈ f.unavailable) ∧
    (∀ port ∈ f.unavailable, Registered port → port ∈ f.services) ∧
    f.algorithm.Obfuscates

/-! ## Facts about the rules -/

/-- The traditional algorithm checks the range from `next_ephemeral` upward,
going on at `min_ephemeral` after `max_ephemeral`. -/
example : traditionalPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 1026 = [1026, 1027, 1024, 1025] := by
  decide

/-- Algorithm 3 checks the range from `min_ephemeral + (next_ephemeral +
offset) % num_ephemeral` upward. -/
example : hashPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 32 1 2 = [1027, 1024, 1025, 1026] := by
  decide

/-- Algorithm 4's `table[index]` goes from 65535 to 0. -/
example : doubleHashPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 32 0 65535 =
    [1024 + 65535 % 4, 1024, 1025, 1026] := by
  decide

/-- Algorithm 5 moves `next_ephemeral` on by `random() % N + 1` before each
port. -/
example : incrementPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 32 500 0 [0, 1, 2, 3] =
    [1025, 1027, 1026, 1026] := by
  decide

/-- RFC 6056 5: a system with large lists of unavailable ports, or that excludes
all IANA Registered Ports without modification, may not use Algorithm 1; it may
use Algorithm 3. -/
example : ¬ ({ range := Range.whole, algorithm := .simple, largeLists := true } : Facts).Permitted :=
  fun h => h (Or.inl rfl) rfl

example (u : List Nat) (hu : ∀ p, Registered p → p ∈ u) :
    ¬ ({ range := Range.whole, algorithm := .simple, unavailable := u } : Facts).Permitted :=
  fun h => h (Or.inr hu) rfl

example : ({ range := Range.whole, algorithm := .hash, largeLists := true } : Facts).Permitted :=
  fun _ h => by cases h

end Udp.Ephemeral
