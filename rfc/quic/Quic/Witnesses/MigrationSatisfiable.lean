import Quic.Witnesses.Fixtures

section

namespace QuicSpec.MigrationSatisfiable
open QuicSpec QuicSpec.Migration
theorem trace_length : tr.length = 11 := rfl


#print axioms migration_satisfiable
#print axioms ignore_migration_fails
#print axioms stay_on_old_address_fails

end QuicSpec.MigrationSatisfiable

end
