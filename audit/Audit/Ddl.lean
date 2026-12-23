import Audit.Generators

open Leanquill LeanquillAudit

set_option assay.failOnHole true

#assay emitOnDelete using parseColumnDefFor_emit
#assay emitReferences using parseColumnDefFor_emit
#assay emitColumnDefFor using parseColumnDefFor_emit
#assay emitCreateIndex using parseStmtFor_emitStmtFor
#assay emitDropIndex using parseStmtFor_emitStmtFor
#assay canCopyColumn using matchesType_of_canCopyColumn canCopyColumn_iff
