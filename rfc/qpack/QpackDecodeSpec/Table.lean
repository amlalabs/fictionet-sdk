module

public import QpackProtoSpec

@[expose] public section

/-!
The QPACK dynamic table, RFC 9204 sections 3.2.1 to 3.2.6, written from the
RFC text.

The table is the form of RFC 9204 Figures 2 to 4: the entries newest first,
from the Insertion Point to the Dropping Point, with the Insert Count `n`
(section 1.1). The entry at list position `i` has absolute index
`n - 1 - i` (section 3.2.4), and `d`, the count of entries dropped, is `n`
minus the number of entries. Eviction removes entries from the end of the
list, the Dropping Point (section 3.2.2).

QPACK's own rules stay outside the table: an entry larger than the capacity
is an encoder-stream error and is never inserted (section 3.2.2), and an
entry may be evicted only once acknowledged and unreferenced (section 2.1.1).
Both are in `QpackDecodeSpec.State`.
-/

namespace Qpack

/- RFC 9204 §1.1, verbatim:

   The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT",
   "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and
   "OPTIONAL" in this document are to be interpreted as described in
   BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all
   capitals, as shown here.

   The following terms are used in this document:

   HTTP fields:  Metadata sent as part of an HTTP message.  The term
      encompasses both header and trailer fields.  Colloquially, the
      term "headers" has often been used to refer to HTTP header fields
      and trailer fields; this document uses "fields" for generality.

   HTTP field line:  A name-value pair sent as part of an HTTP field
      section.  See Sections 6.3 and 6.5 of [HTTP].

   HTTP field value:  Data associated with a field name, composed from
      all field line values with that field name in that section,
      concatenated together with comma separators.

   Field section:  An ordered collection of HTTP field lines associated
      with an HTTP message.  A field section can contain multiple field
      lines with the same name.  It can also contain duplicate field
      lines.  An HTTP message can include both header and trailer
      sections.

   Representation:  An instruction that represents a field line,
      possibly by reference to the dynamic and static tables.

   Encoder:  An implementation that encodes field sections.

   Decoder:  An implementation that decodes encoded field sections.

   Absolute Index:  A unique index for each entry in the dynamic table.

   Base:  A reference point for relative and post-Base indices.
      Representations that reference dynamic table entries are relative
      to a Base.

   Insert Count:  The total number of entries inserted in the dynamic
      table.

   Note that QPACK is a name, not an abbreviation.
-/

/- RFC 9204 §3.2.4, verbatim:

   Each entry possesses an absolute index that is fixed for the lifetime
   of that entry.  The first entry inserted has an absolute index of 0;
   indices increase by one with each insertion.
-/

/- RFC 9204 §3.2.2, verbatim:

   The encoder sets the capacity of the dynamic table, which serves as
   the upper limit on its size.  The initial capacity of the dynamic
   table is zero.  The encoder sends a Set Dynamic Table Capacity
   instruction (Section 4.3.1) with a non-zero capacity to begin using
   the dynamic table.

   Before a new entry is added to the dynamic table, entries are evicted
   from the end of the dynamic table until the size of the dynamic table
   is less than or equal to (table capacity - size of new entry).  The
   encoder MUST NOT cause a dynamic table entry to be evicted unless
   that entry is evictable; see Section 2.1.1.  The new entry is then
   added to the table.  It is an error if the encoder attempts to add an
   entry that is larger than the dynamic table capacity; the decoder
   MUST treat this as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.

   A new entry can reference an entry in the dynamic table that will be
   evicted when adding this new entry into the dynamic table.
   Implementations are cautioned to avoid deleting the referenced name
   or value if the referenced entry is evicted from the dynamic table
   prior to inserting the new entry.

   Whenever the dynamic table capacity is reduced by the encoder
   (Section 4.3.1), entries are evicted from the end of the dynamic
   table until the size of the dynamic table is less than or equal to
   the new table capacity.  This mechanism can be used to completely
   clear entries from the dynamic table by setting a capacity of 0,
   which can subsequently be restored.
-/

/-- Section 3.2: the dynamic table, a list of field lines in first-in,
first-out order, initially empty. `entries` is newest first, from the
Insertion Point to the Dropping Point of Figure 2. `insertCount` is the
Insert Count, the total number of entries inserted (Section 1.1, `n` in
Figures 2 to 4); the entry at list position `i` has absolute index
`insertCount - 1 - i` (Section 3.2.4). `capacity` is the capacity the encoder
set, initially zero (Section 3.2.2). Duplicate entries and empty values are
allowed (Section 3.2). -/
structure DynTable where
  capacity : Nat := 0
  insertCount : Nat := 0
  entries : List Entry := []
  deriving DecidableEq, Repr

/- RFC 9204 §3.2.1, verbatim:

   The size of the dynamic table is the sum of the size of its entries.

   The size of an entry is the sum of its name's length in bytes, its
   value's length in bytes, and 32 additional bytes.  The size of an
   entry is calculated using the length of its name and value without
   Huffman encoding applied.
-/

/-- Section 3.2.1: the size of the table is the sum of the sizes of its
entries. -/
def DynTable.size (t : DynTable) : Nat := (t.entries.map Entry.size).sum

/-- The count of entries dropped, `d` in Figures 2 to 4. -/
def DynTable.dropped (t : DynTable) : Nat := t.insertCount - t.entries.length

/- RFC 9204 §3.2.4, verbatim:

   Each entry possesses an absolute index that is fixed for the lifetime
   of that entry.  The first entry inserted has an absolute index of 0;
   indices increase by one with each insertion.
-/

/-- Section 3.2.4: the entry with absolute index `a`. The newest entry has
absolute index `insertCount - 1` and sits at position 0, so absolute index
`a` sits at position `insertCount - 1 - a`. `none` when `a` was never
inserted (`a ≥ insertCount`) or was dropped (`a < dropped`, past the end of
the list). -/
def DynTable.getAbs (t : DynTable) (a : Nat) : Option Entry :=
  if a < t.insertCount then t.entries[t.insertCount - 1 - a]? else none

/- RFC 9204 §3.2.5, verbatim:

   Relative indices begin at zero and increase in the opposite direction
   from the absolute index.  Determining which entry has a relative
   index of 0 depends on the context of the reference.

   In encoder instructions (Section 4.3), a relative index of 0 refers
   to the most recently inserted value in the dynamic table.  Note that
   this means the entry referenced by a given relative index will change
   while interpreting instructions on the encoder stream.

         +-----+---------------+-------+
         | n-1 |      ...      |   d   |  Absolute Index
         + - - +---------------+ - - - +
         |  0  |      ...      | n-d-1 |  Relative Index
         +-----+---------------+-------+
         ^                             |
         |                             V
   Insertion Point               Dropping Point

   n = count of entries inserted
   d = count of entries dropped

         Figure 2: Example Dynamic Table Indexing - Encoder Stream

   Unlike in encoder instructions, relative indices in field line
   representations are relative to the Base at the beginning of the
   encoded field section; see Section 4.5.1.  This ensures that
   references are stable even if encoded field sections and dynamic
   table updates are processed out of order.

   In a field line representation, a relative index of 0 refers to the
   entry with absolute index equal to Base - 1.

                  Base
                   |
                   V
       +-----+-----+-----+-----+-------+
       | n-1 | n-2 | n-3 | ... |   d   |  Absolute Index
       +-----+-----+  -  +-----+   -   +
                   |  0  | ... | n-d-3 |  Relative Index
                   +-----+-----+-------+

   n = count of entries inserted
   d = count of entries dropped
   In this example, Base = n - 2

        Figure 3: Example Dynamic Table Indexing - Relative Index in
                               Representation
-/

/-- Section 3.2.5, encoder instructions: relative index 0 is the most recently
inserted entry, the first in the list, and relative index `r` is the entry at
position `r` (Figure 2). -/
def DynTable.getRel (t : DynTable) (r : Nat) : Option Entry :=
  t.entries[r]?

/- RFC 9204 §3.2.2, verbatim:

   The encoder sets the capacity of the dynamic table, which serves as
   the upper limit on its size.  The initial capacity of the dynamic
   table is zero.  The encoder sends a Set Dynamic Table Capacity
   instruction (Section 4.3.1) with a non-zero capacity to begin using
   the dynamic table.

   Before a new entry is added to the dynamic table, entries are evicted
   from the end of the dynamic table until the size of the dynamic table
   is less than or equal to (table capacity - size of new entry).  The
   encoder MUST NOT cause a dynamic table entry to be evicted unless
   that entry is evictable; see Section 2.1.1.  The new entry is then
   added to the table.  It is an error if the encoder attempts to add an
   entry that is larger than the dynamic table capacity; the decoder
   MUST treat this as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.

   A new entry can reference an entry in the dynamic table that will be
   evicted when adding this new entry into the dynamic table.
   Implementations are cautioned to avoid deleting the referenced name
   or value if the referenced entry is evicted from the dynamic table
   prior to inserting the new entry.

   Whenever the dynamic table capacity is reduced by the encoder
   (Section 4.3.1), entries are evicted from the end of the dynamic
   table until the size of the dynamic table is less than or equal to
   the new table capacity.  This mechanism can be used to completely
   clear entries from the dynamic table by setting a capacity of 0,
   which can subsequently be restored.
-/

/-- Section 3.2.2, on a list oldest first: while the size of the entries is
above `limit`, evict the oldest one, the end of the dynamic table. -/
def evictOldest (limit : Nat) : List Entry → List Entry
  | [] => []
  | oldest :: newer =>
    if ((oldest :: newer).map Entry.size).sum ≤ limit then oldest :: newer
    else evictOldest limit newer

/-- Section 3.2.2: "entries are evicted from the end of the dynamic table
until the size of the dynamic table is less than or equal to" `limit`. The
end of the table is the end of `es`, which is newest first. -/
def evictUntil (limit : Nat) (es : List Entry) : List Entry :=
  (evictOldest limit es.reverse).reverse

/-- The absolute indices that `evictUntil limit` removes from `t`: the oldest
ones, starting at `t.dropped`. -/
def DynTable.evictedFor (t : DynTable) (limit : Nat) : List Nat :=
  List.range' t.dropped (t.entries.length - (evictUntil limit t.entries).length)

/- RFC 9204 §3.2.2, verbatim:

   The encoder sets the capacity of the dynamic table, which serves as
   the upper limit on its size.  The initial capacity of the dynamic
   table is zero.  The encoder sends a Set Dynamic Table Capacity
   instruction (Section 4.3.1) with a non-zero capacity to begin using
   the dynamic table.

   Before a new entry is added to the dynamic table, entries are evicted
   from the end of the dynamic table until the size of the dynamic table
   is less than or equal to (table capacity - size of new entry).  The
   encoder MUST NOT cause a dynamic table entry to be evicted unless
   that entry is evictable; see Section 2.1.1.  The new entry is then
   added to the table.  It is an error if the encoder attempts to add an
   entry that is larger than the dynamic table capacity; the decoder
   MUST treat this as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.

   A new entry can reference an entry in the dynamic table that will be
   evicted when adding this new entry into the dynamic table.
   Implementations are cautioned to avoid deleting the referenced name
   or value if the referenced entry is evicted from the dynamic table
   prior to inserting the new entry.

   Whenever the dynamic table capacity is reduced by the encoder
   (Section 4.3.1), entries are evicted from the end of the dynamic
   table until the size of the dynamic table is less than or equal to
   the new table capacity.  This mechanism can be used to completely
   clear entries from the dynamic table by setting a capacity of 0,
   which can subsequently be restored.
-/

/-- Section 3.2.2: before a new entry is added, entries are evicted until the
size is at most (table capacity - size of new entry); then the entry is added
at the Insertion Point, with the next absolute index (Section 3.2.4). An entry
larger than the capacity is an error, not an insertion (Section 3.2.2); the
callers (`applyEncoderInstr`, `EncoderMaySend`) check `e.size ≤ t.capacity`
first. -/
def DynTable.insert (t : DynTable) (e : Entry) : DynTable :=
  { t with insertCount := t.insertCount + 1, entries := e :: evictUntil (t.capacity - e.size) t.entries }

/- RFC 9204 §3.2.2, verbatim:

   The encoder sets the capacity of the dynamic table, which serves as
   the upper limit on its size.  The initial capacity of the dynamic
   table is zero.  The encoder sends a Set Dynamic Table Capacity
   instruction (Section 4.3.1) with a non-zero capacity to begin using
   the dynamic table.

   Before a new entry is added to the dynamic table, entries are evicted
   from the end of the dynamic table until the size of the dynamic table
   is less than or equal to (table capacity - size of new entry).  The
   encoder MUST NOT cause a dynamic table entry to be evicted unless
   that entry is evictable; see Section 2.1.1.  The new entry is then
   added to the table.  It is an error if the encoder attempts to add an
   entry that is larger than the dynamic table capacity; the decoder
   MUST treat this as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.

   A new entry can reference an entry in the dynamic table that will be
   evicted when adding this new entry into the dynamic table.
   Implementations are cautioned to avoid deleting the referenced name
   or value if the referenced entry is evicted from the dynamic table
   prior to inserting the new entry.

   Whenever the dynamic table capacity is reduced by the encoder
   (Section 4.3.1), entries are evicted from the end of the dynamic
   table until the size of the dynamic table is less than or equal to
   the new table capacity.  This mechanism can be used to completely
   clear entries from the dynamic table by setting a capacity of 0,
   which can subsequently be restored.
-/

/- RFC 9204 §4.3.1, verbatim:

   An encoder informs the decoder of a change to the dynamic table
   capacity using an instruction that starts with the '001' 3-bit
   pattern.  This is followed by the new dynamic table capacity
   represented as an integer with a 5-bit prefix; see Section 4.1.1.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 | 1 |   Capacity (5+)   |
   +---+---+---+-------------------+

                    Figure 5: Set Dynamic Table Capacity

   The new capacity MUST be lower than or equal to the limit described
   in Section 3.2.3.  In HTTP/3, this limit is the value of the
   SETTINGS_QPACK_MAX_TABLE_CAPACITY parameter (Section 5) received from
   the decoder.  The decoder MUST treat a new dynamic table capacity
   value that exceeds this limit as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.

   Reducing the dynamic table capacity can cause entries to be evicted;
   see Section 3.2.2.  This MUST NOT cause the eviction of entries that
   are not evictable; see Section 2.1.1.  Changing the capacity of the
   dynamic table is not acknowledged as this instruction does not insert
   an entry.
-/

/-- Sections 3.2.2 and 4.3.1: a new capacity evicts entries until the size is
at most the new capacity. -/
def DynTable.setCapacity (t : DynTable) (c : Nat) : DynTable :=
  { t with capacity := c, entries := evictUntil c t.entries }

/-- Section 3.2.4: absolute index `a` names the entry at position
`insertCount - 1 - a`, newest first. -/
theorem DynTable.getAbs_eq_entry (t : DynTable) (a : Nat) :
    t.getAbs a = if a < t.insertCount then t.entries[t.insertCount - 1 - a]? else none := rfl

end Qpack
